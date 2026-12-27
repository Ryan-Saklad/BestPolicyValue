module

public import BestPolicyValue.Causal.LogValue.HiddenRule
public import BestPolicyValue.Foundations.Probability.Vector

@[expose] public section

/-! # Changing one row of a random table

For an i.i.d. log of coin outcomes, the Gram form for perturbations on one row
does not depend on the other rows. A bounded test therefore has nearly the same
mean under two priors on the row when the Gram form of their difference is small.
Coordinate averaging accumulates these bounds across rows. Clipping gives a test
for every randomized estimator, and Jensen's inequality controls its bias by the squared risk.

For the row-by-row comparison of priors in estimating pass@k, see Gill, Kim,
Bu and Bu (2026), Appendix A.2, DOI 10.5281/zenodo.25402800. Here we bound the
bias directly for a fixed number of records and allow a different alphabet,
pair of priors and contribution to the target in each row.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

section Gram

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

/-- A test bounded by one sees a signed mixture of square-integrable densities
by at most the square root of the corresponding Gram form. -/
theorem signed_test_sq_le_gram (w : ι → ℝ) {D : ι → Ω → ℝ} (hD : ∀ i, MemLp (D i) 2 μ)
    {f : Ω → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    (∑ i, w i * ∫ x, D i x * f x ∂μ) ^ 2 ≤
    ∑ i, ∑ j, w i * w j * ∫ x, D i x * D j x ∂μ := by
  let g (x : Ω) := ∑ i, w i * D i x
  have hg : MemLp g 2 μ :=
    memLp_finsetSum _ (f := fun i x => w i * D i x) fun i _ => (hD i).const_mul _
  have hf' : MemLp f 2 μ := memLp_two_of_bound hf hf1
  have one : (∫ x, f x ^ 2 ∂μ) ≤ 1 := by
    have hb := integral_mono hf'.integrable_sq (integrable_const (1 : ℝ)) fun x => by
      change f x ^ 2 ≤ 1
      have := abs_le.mp (hf1 x)
      nlinarith [this.1, this.2]
    simpa using hb
  have mean : (∫ x, g x * f x ∂μ) = ∑ i, w i * ∫ x, D i x * f x ∂μ := by
    simp only [g, Finset.sum_mul, mul_assoc]
    have hi (i) : Integrable (fun x => w i * (D i x * f x)) μ :=
      ((hD i).integrable_mul hf').const_mul _
    rw [integral_finsetSum _ fun i _ => hi i]
    simp_rw [integral_const_mul]
  have second : (∫ x, g x ^ 2 ∂μ) = ∑ i, ∑ j, w i * w j * ∫ x, D i x * D j x ∂μ := by
    have e (x) : g x ^ 2 = ∑ i, ∑ j, w i * w j * (D i x * D j x) := by
      simp only [sq, g, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    have hi (i j) : Integrable (fun x => w i * w j * (D i x * D j x)) μ :=
      ((hD i).integrable_mul (hD j)).const_mul _
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_const_mul]
  rw [← mean, ← second]
  exact (sq_integral_mul_le hg hf').trans
    (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) one)

omit [MeasurableSpace Ω] in
/-- Densities of coin tilts on disjoint sets of contexts compose by multiplication. -/
theorem coinTilt_add_of_disjoint {a b : Ω → ℝ} (h : ∀ v, a v = 0 ∨ b v = 0)
    {m : ℕ} (x : Fin m → Ω × I) :
    coinTilt (a + b) x = coinTilt a x * coinTilt b x := by
  simp only [coinTilt, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h (x i).1 with h | h <;> simp [h]

/-- The Gram bound for a test when a baseline coin rule is arbitrary outside the
perturbed region. Sampling from a fixed number of i.i.d. records gives an exact
power of the inner product kernel. -/
theorem coin_signed_test_sq_le_gram {a : Ω → ℝ} (ha : Measurable a) (ha1 : ∀ v, |a v| ≤ 1)
    {b : ι → Ω → ℝ} (hb : ∀ i, Measurable (b i)) (hb1 : ∀ i v, |b i v| ≤ 1)
    (hab : ∀ i v, a v = 0 ∨ b i v = 0)
    {n : ℕ} {f : (Fin n → Ω × I) → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (w : ι → ℝ) :
    (∑ i, w i * ∫ x, f x ∂logLaw μ id (coinRule (a + b i)) n) ^ 2 ≤
    ∑ i, ∑ j, w i * w j * (1 + ∫ v, b i v * b j v ∂μ) ^ n := by
  have := isMarkovKernel_coinRule ha ha1
  let Q := logLaw μ id (coinRule a) n
  have h1 (i) (v) : |(a + b i) v| ≤ 1 := by
    rcases hab i v with h | h
    · simpa [h] using hb1 i v
    · simpa [h] using ha1 v
  have hm (i) : Measurable (a + b i) := ha.add (hb i)
  have mean (i) : (∫ x, f x ∂logLaw μ id (coinRule (a + b i)) n) =
      ∫ x, coinTilt (b i) x * f x ∂Q := by
    dsimp only [Q]
    rw [integral_logLaw_coinRule (hm i) (h1 i), integral_logLaw_coinRule ha ha1]
    simp_rw [coinTilt_add_of_disjoint (hab i), mul_assoc]
  have second (i j) :
      (∫ x, coinTilt (b i) x * coinTilt (b j) x ∂Q) =
       (1 + ∫ v, b i v * b j v ∂μ) ^ n := by
    have e (v) : b i v * b j v = (a + b i) v * b j v := by
      rcases hab j v with h | h <;> simp [h]
    dsimp only [Q]
    rw [integral_logLaw_coinRule ha ha1]
    simp_rw [e, ← mul_assoc, ← coinTilt_add_of_disjoint (hab i)]
    exact integral_coinTilt_mul_coinTilt (hm i) (h1 i) (hb j) (hb1 j)
  have hD (i) : MemLp (coinTilt (b i)) 2 Q :=
    memLp_two_of_bound (measurable_coinTilt (hb i) n) (C := 2 ^ n)
      fun x => by rw [abs_of_nonneg (coinTilt_nonneg (hb1 i) x)]; exact coinTilt_le (hb1 i) x
  simp_rw [mean, ← second]
  exact signed_test_sq_le_gram w hD hf hf1

end Gram

/-- Each coordinate has its own alphabet, two probability laws and a lower
bound on the increase in expectation caused by replacing one law by the other.
If this bound holds with every other coordinate fixed, the sum of the increases
is at most the range of the function. -/
theorem weighted_coordinate_gap_le_range {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {p q : (i : ι) → A i → ℝ}
    (hp : ∀ i, IsProbVec (p i)) (hq : ∀ i, IsProbVec (q i))
    (U : Finset ι) {f : ((i : ι) → A i) → ℝ} {l u : ℝ} {t : ι → ℝ}
    (hlo : ∀ x, l ≤ f x) (hhi : ∀ x, f x ≤ u)
    (hstep : ∀ i ∈ U, ∀ x, t i ≤ ∑ a, (p i a - q i a) * f (Function.update x i a)) :
    ∑ i ∈ U, t i ≤ u - l := by
  induction U using Finset.induction_on generalizing f u with
  | empty =>
    let x (i : ι) : A i := Classical.choice (inferInstance : Nonempty (A i))
    simpa using sub_nonneg.mpr ((hlo x).trans (hhi x))
  | @insert i U hi ih =>
    let g (x : (j : ι) → A j) := ∑ a, q i a * f (Function.update x i a)
    have gl (x) : l ≤ g x := by
      calc l = ∑ a, q i a * l := by rw [← Finset.sum_mul, (hq i).2, one_mul]
        _ ≤ g x := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hlo _) ((hq i).1 a)
    have gu (x) : g x ≤ u - t i := by
      have h := hstep i (Finset.mem_insert_self _ _) x
      simp only [sub_mul, Finset.sum_sub_distrib] at h
      have ub : ∑ a, p i a * f (Function.update x i a) ≤ u := by
        calc _ ≤ ∑ a, p i a * u := Finset.sum_le_sum fun a _ =>
                 mul_le_mul_of_nonneg_left (hhi _) ((hp i).1 a)
          _ = u := by rw [← Finset.sum_mul, (hp i).2, one_mul]
      unfold g
      linarith
    have gs (j) (hj : j ∈ U) (x) :
        t j ≤ ∑ b, (p j b - q j b) * g (Function.update x j b) := by
      have hji : j ≠ i := by rintro rfl; exact hi hj
      calc t j = ∑ a, q i a * t j := by rw [← Finset.sum_mul, (hq i).2, one_mul]
        _ ≤ ∑ a, q i a * ∑ b,
              (p j b - q j b) * f (Function.update (Function.update x i a) j b) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (hstep j (Finset.mem_insert_of_mem hj) _) ((hq i).1 a)
        _ = _ := by
          simp only [g, Finset.mul_sum, Function.update_comm hji]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    have h := ih gl gu gs
    rw [Finset.sum_insert hi]
    linarith

/-- If changing a coordinate from the law `q` to the law `p` increases the
expectation by at least `t` with every other coordinate held fixed, the range
of the function has width at least `t` times the number of such coordinates.
Averaging over one coordinate preserves the inequality for every other one. -/
theorem coordinate_gap_le_range {ι A : Type*} [DecidableEq ι] [Fintype A] [Nonempty A]
    {p q : A → ℝ} (hp : IsProbVec p) (hq : IsProbVec q)
    (U : Finset ι) {f : (ι → A) → ℝ} {l u t : ℝ}
    (hlo : ∀ x, l ≤ f x) (hhi : ∀ x, f x ≤ u)
    (hstep : ∀ i ∈ U, ∀ x, t ≤ ∑ a, (p a - q a) * f (Function.update x i a)) :
    U.card * t ≤ u - l := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using weighted_coordinate_gap_le_range
    (A := fun _ : ι => A) (p := fun _ => p) (q := fun _ => q) (t := fun _ => t)
    (fun _ => hp) (fun _ => hq) U hlo hhi hstep

section Kernel

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    (T : Kernel X ℝ) [IsMarkovKernel T]

/-- Jensen's bound applied to the normalized error. -/
private theorem normalized_bias_sq {f : X → ℝ} (fm : Measurable f)
    (f01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (M : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal ((M * ((∫ x, f x ∂P) - y)) ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal ((M * (f x - y)) ^ 2) ∂P := by
  have hi : Integrable f P := integrable_of_mem_Icc fm f01
  have h2 : MemLp (fun x => M * (f x - y)) 2 P := by
    have hb : ∀ x, |f x - y| ≤ 1 := fun x => abs_le.mpr
      ⟨by linarith [(f01 x).1, hy.2], by linarith [(f01 x).2, hy.1]⟩
    exact (memLp_two_of_bound (P := P) (fm.sub_const y) hb).const_mul M
  have h := sq_integral_le h2
  rw [integral_const_mul, integral_sub hi (integrable_const _)] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (.of_forall fun _ => sq_nonneg _)]

/-- A randomized estimator can be turned into a bounded deterministic test.
The clipping interval runs from `base` to `base + M`. The same test works for
all targets in that interval and all input laws. -/
theorem exists_normalized_policy_test (base : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      ∀ (P : Measure X) [IsProbabilityMeasure P] {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      (∀ {ε δ : ℝ}, 0 ≤ ε →
        ENNReal.ofReal (1 - δ) ≤ ∫⁻ x, T x {t | |t - (base + M * y)| ≤ ε} ∂P →
        |(∫ x, f x ∂P) - y| ≤ ε / M + δ) ∧
      ENNReal.ofReal ((M * ((∫ x, f x ∂P) - y)) ^ 2) ≤ squaredError P T (base + M * y) := by
  let g (t : ℝ) := max 0 (min ((t - base) / M) 1)
  have gm : Measurable g := by unfold g; fun_prop
  have g01 (t) : g t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have gi (x) : Integrable g (T x) := integrable_of_mem_Icc gm g01
  let f (x) := ∫ t, g t ∂T x
  have fm : Measurable f := (gm.stronglyMeasurable.integral_kernel (κ := T)).measurable
  have f01 (x) : f x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun t => (g01 t).1, ?_⟩
    simpa [f] using integral_mono (gi x) (integrable_const (1 : ℝ)) fun t => (g01 t).2
  refine ⟨f, fm, f01, ?_⟩
  intro P _ y hy
  have bound (t ε : ℝ) (hε : 0 ≤ ε) (ht : |t - (base + M * y)| ≤ ε) :
      |g t - y| ≤ ε / M := by
    have hb := abs_le.mp ht
    have lb : y - ε / M ≤ (t - base) / M := by
      rw [le_div_iff₀ hM]; field_simp; nlinarith [hb.1]
    have ub : (t - base) / M ≤ y + ε / M := by
      rw [div_le_iff₀ hM]; field_simp; nlinarith [hb.2]
    have d0 : 0 ≤ ε / M := by positivity
    have a : y - ε / M ≤ g t :=
      le_max_of_le_right (le_min lb (by linarith [hy.2]))
    have b : g t ≤ y + ε / M :=
      max_le (by linarith [hy.1]) (min_le_of_left_le ub)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  case right =>
    refine (normalized_bias_sq (P := P) fm f01 M hy).trans (lintegral_mono fun x => ?_)
    refine (normalized_bias_sq (P := T x) gm g01 M hy).trans (lintegral_mono fun t => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (M * (g t - y)), ← sq_abs (t - (base + M * y)), abs_mul, abs_of_pos hM]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (bound t _ (abs_nonneg _) le_rfl)
  intro ε δ hε good
  let E := {t : ℝ | |t - (base + M * y)| ≤ ε}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  let r (x) := (T x).real E
  have rm : Measurable r := (T.measurable_coe hE).ennreal_toReal
  have ri : Integrable r P := integrable_of_mem_Icc rm fun _ =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [lintegral_answer T hE] at good
  have rge : 1 - δ ≤ ∫ x, r x ∂P :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => measureReal_nonneg)).mp good
  have hx (x) : |f x - y| + r x ≤ 1 + ε / M := by
    have aux (t) : |g t - y| + E.indicator (1 : ℝ → ℝ) t ≤ 1 + ε / M := by
      by_cases ht : t ∈ E
      · rw [indicator_of_mem ht, Pi.one_apply]
        linarith [bound t ε hε ht]
      · rw [indicator_of_notMem ht, add_zero]
        have := g01 t
        have d0 : 0 ≤ ε / M := by positivity
        exact abs_le.mpr ⟨by linarith [this.1, hy.2], by linarith [this.2, hy.1]⟩
    have hi : Integrable (fun t => g t - y) (T x) := (gi x).sub (integrable_const _)
    have iE : Integrable (E.indicator (1 : ℝ → ℝ)) (T x) :=
      (integrable_const (1 : ℝ)).indicator hE
    have h := integral_mono (hi.abs.add iE) (integrable_const (1 + ε / M)) aux
    simp only [Pi.add_apply] at h
    rw [integral_add hi.abs iE, integral_indicator_one hE] at h
    have hab := abs_integral_le_integral_abs (μ := T x) (f := fun t => g t - y)
    rw [integral_sub (gi x) (integrable_const _)] at hab
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h hab
    exact (add_le_add hab le_rfl).trans h
  have fi : Integrable f P := integrable_of_mem_Icc fm f01
  have hi : Integrable (fun x => f x - y) P := fi.sub (integrable_const _)
  have h := integral_mono (hi.abs.add ri) (integrable_const (1 + ε / M)) hx
  simp only [Pi.add_apply] at h
  rw [integral_add hi.abs ri] at h
  have hab := abs_integral_le_integral_abs (μ := P) (f := fun x => f x - y)
  rw [integral_sub fi (integrable_const _)] at hab
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h hab
  linarith

end Kernel

end BestPolicyValue.Causal.LogValue
