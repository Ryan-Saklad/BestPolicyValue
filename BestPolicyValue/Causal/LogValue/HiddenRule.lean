module

public import BestPolicyValue.Causal.LogValue.InformationLine

@[expose] public section

/-! # A rule that is drawn at random

A tool for lower bounds. In the first world the outcome is a fair coin. In the second world a rule
is drawn at random from a finite list, and then all records follow this rule.

* `integral_coinTilt_mul_coinTilt`: the mean of the product of the densities of two rules.
* `hidden_rule_floor`: if a yes has at most the probability `1/3` in the first world and at least
  the probability `2/3` under each rule of the list, then the second moment of the mean density is
  at least `13/9`.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem coinRule_yes_no {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) (v : Ω) :
    coinRule h v {0, 1} = 1 := by
  have := isMarkovKernel_coinRule hh h1
  have ms : MeasurableSet ({0, 1} : Set I) := (measurableSet_singleton _).insert _
  have e := integral_coinRule_apply hh h1 (({0, 1} : Set I).indicator 1) v
  rw [integral_indicator_one ms] at e
  have h0 : ({0, 1} : Set I).indicator (1 : I → ℝ) 0 = 1 := by simp
  have h2 : ({0, 1} : Set I).indicator (1 : I → ℝ) 1 = 1 := by simp
  rw [h0, h2] at e
  have e1 : (coinRule h v).real {0, 1} = 1 := by rw [e]; ring
  rw [← ofReal_measureReal, e1, ENNReal.ofReal_one]

/-- The probability of an answer in `A`, as a mean of a number between `0` and `1`. -/
theorem lintegral_answer {P : Measure X} [IsProbabilityMeasure P] {Y : Type*} [MeasurableSpace Y]
    (T : Kernel X Y) [IsMarkovKernel T] {A : Set Y} (hA : MeasurableSet A) :
    ∫⁻ x, T x A ∂P = ENNReal.ofReal (∫ x, (T x).real A ∂P) := by
  have hm : Measurable fun x => (T x).real A := (T.measurable_coe hA).ennreal_toReal
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_of_mem_Icc hm fun x => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (.of_forall fun x => measureReal_nonneg)]
  simp [Measure.real]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}

theorem integral_coinTilt_mul_coinTilt {h h' : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1)
    (hh' : Measurable h') (h1' : ∀ v, |h' v| ≤ 1) :
    ∫ x, coinTilt h x * coinTilt h' x ∂coinLog μ m = (1 + ∫ v, h v * h' v ∂μ) ^ m := by
  have b {g : Ω → ℝ} (g1 : ∀ v, |g v| ≤ 1) (r : Ω × I) : |1 + g r.1 * side r.2| ≤ 2 := by
    have : |g r.1 * side r.2| ≤ 1 := by
      rw [abs_mul]; exact unit_mul_le (g1 _) (abs_nonneg _) (abs_side_le _)
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have e (x : Fin m → Ω × I) : coinTilt h x * coinTilt h' x =
      ∏ i, ((1 + h (x i).1 * side (x i).2) * (1 + h' (x i).1 * side (x i).2)) := by
    simp only [coinTilt]; rw [Finset.prod_mul_distrib]
  simp_rw [e]
  rw [integral_coinLog_prod (f := fun r => (1 + h r.1 * side r.2) * (1 + h' r.1 * side r.2))
    ((measurable_tiltFactor hh).mul (measurable_tiltFactor hh')) (C := 2 * 2) fun r => by
      rw [abs_mul]; exact mul_le_mul (b h1 r) (b h1' r) (abs_nonneg _) zero_le_two]
  congr 1
  have e2 (v : Ω) : ((1 + h v * side 0) * (1 + h' v * side 0) +
      (1 + h v * side 1) * (1 + h' v * side 1)) / 2 = 1 + h v * h' v := by
    rw [side_zero, side_one]; ring
  simp_rw [e2]
  have hi : Integrable (fun v => h v * h' v) μ :=
    integrable_of_abs_le (hh.mul hh') (C := 1) fun v => by
      rw [abs_mul]; exact unit_mul_le (h1 v) (abs_nonneg _) (h1' v)
  rw [integral_add (integrable_const _) hi]
  simp

/-- **A rule that is drawn at random cannot be found from too few records.** -/
theorem hidden_rule_floor {ι : Type*} [Fintype ι] [Nonempty ι] {h : ι → Ω → ℝ}
    (hh : ∀ i, Measurable (h i)) (h1 : ∀ i v, |h i v| ≤ 1) {n : (Fin m → Ω × I) → ℝ}
    (hn : Measurable n) (n01 : ∀ x, n x ∈ Icc (0 : ℝ) 1) (no : ∫ x, n x ∂coinLog μ m ≤ 1 / 3)
    (yes : ∀ i, 2 / 3 ≤ ∫ x, coinTilt (h i) x * n x ∂coinLog μ m) :
    13 / 9 ≤ (∑ i, ∑ j, (1 + ∫ v, h i v * h j v ∂μ) ^ m) / (Fintype.card ι : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Q := coinLog μ m with hQ
  set f : (Fin m → Ω × I) → ℝ := fun x => (∑ i, coinTilt (h i) x) / N with hf
  have fm : Measurable f :=
    (Finset.measurable_fun_sum _ fun i _ => measurable_coinTilt (hh i) m).div_const _
  have ti (i : ι) : Integrable (coinTilt (h i)) Q := integrable_coinTilt (hh i) (h1 i) m
  have f0 (x) : 0 ≤ f x := div_nonneg (Finset.sum_nonneg fun i _ => coinTilt_nonneg (h1 i) x) N0.le
  have f2 (x) : f x ≤ 2 ^ m := by
    rw [hf, div_le_iff₀ N0]
    refine (Finset.sum_le_sum fun i _ => coinTilt_le (h1 i) x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have fint : ∫ x, f x ∂Q = 1 := by
    simp only [hf]
    rw [integral_div, integral_finsetSum _ fun i _ => ti i]
    simp_rw [hQ, integral_coinTilt (hh _) (h1 _) m]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self N0.ne']
  have tni (i : ι) : Integrable (fun x => coinTilt (h i) x * n x) Q :=
    integrable_of_mem_Icc ((measurable_coinTilt (hh i) m).mul hn) (a := 0) (b := 2 ^ m) fun x =>
      ⟨mul_nonneg (coinTilt_nonneg (h1 i) x) (n01 x).1,
        (mul_le_of_le_one_right (coinTilt_nonneg (h1 i) x) (n01 x).2).trans (coinTilt_le (h1 i) x)⟩
  have fn : 2 / 3 ≤ ∫ x, f x * n x ∂Q := by
    have e (x) : f x * n x = (∑ i, coinTilt (h i) x * n x) / N := by
      simp only [hf]; rw [div_mul_eq_mul_div, Finset.sum_mul]
    simp_rw [e]
    rw [integral_div, integral_finsetSum _ fun i _ => tni i, le_div_iff₀ N0]
    calc 2 / 3 * N = ∑ _i : ι, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => yes i
  have fL : MemLp (fun x => f x - 1) 2 Q :=
    memLp_two_of_bound (fm.sub_const 1) (C := 2 ^ m + 1) fun x =>
      abs_le.2 ⟨by linarith [f0 x, f2 x], by linarith [f2 x]⟩
  have nL : MemLp (fun x => n x - 1 / 2) 2 Q :=
    memLp_two_of_bound (hn.sub_const _) (C := 1 / 2) fun x =>
      abs_le.2 ⟨by linarith [(n01 x).1], by linarith [(n01 x).2]⟩
  have fi : Integrable f Q := integrable_of_mem_Icc fm fun x => ⟨f0 x, f2 x⟩
  have ni : Integrable n Q := integrable_of_mem_Icc hn n01
  have fni : Integrable (fun x => f x * n x) Q :=
    integrable_of_mem_Icc (fm.mul hn) (a := 0) (b := 2 ^ m) fun x =>
      ⟨mul_nonneg (f0 x) (n01 x).1, (mul_le_of_le_one_right (f0 x) (n01 x).2).trans (f2 x)⟩
  have gap : 1 / 3 ≤ ∫ x, (f x - 1) * (n x - 1 / 2) ∂Q := by
    have e (x) : (f x - 1) * (n x - 1 / 2) = f x * n x - n x - (f x - 1) / 2 := by ring
    simp_rw [e]
    have i1 : Integrable (fun x => f x * n x - n x) Q := fni.sub ni
    have i2 : Integrable (fun x => f x - 1) Q := fi.sub (integrable_const _)
    rw [integral_sub i1 (i2.div_const 2), integral_sub fni ni, integral_div,
      integral_sub fi (integrable_const _), fint]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self, zero_div]
    linarith
  have half : ∫ x, (n x - 1 / 2) ^ 2 ∂Q ≤ 1 / 4 := by
    have := integral_mono (μ := Q) nL.integrable_sq (integrable_const (1 / 4 : ℝ)) fun x => by
      have := n01 x
      change (n x - 1 / 2) ^ 2 ≤ 1 / 4
      nlinarith [this.1, this.2]
    simpa using this
  have cs := sq_integral_mul_le fL nL
  have var : ∫ x, (f x - 1) ^ 2 ∂Q = ∫ x, f x * f x ∂Q - 1 := by
    have e (x) : (f x - 1) ^ 2 = f x * f x - 1 - 2 * (f x - 1) := by ring
    simp_rw [e]
    have i1 : Integrable (fun x => f x * f x) Q :=
      integrable_of_mem_Icc (fm.mul fm) (a := 0) (b := 2 ^ m * 2 ^ m) fun x =>
        ⟨mul_nonneg (f0 x) (f0 x), mul_le_mul (f2 x) (f2 x) (f0 x) (by positivity)⟩
    have i2 : Integrable (fun x => f x * f x - 1) Q := i1.sub (integrable_const _)
    have i3 : Integrable (fun x => f x - 1) Q := fi.sub (integrable_const _)
    rw [integral_sub i2 (i3.const_mul 2), integral_sub i1 (integrable_const _), integral_const_mul,
      integral_sub fi (integrable_const _), fint]
    simp
  have second : ∫ x, f x * f x ∂Q =
      (∑ i, ∑ j, (1 + ∫ v, h i v * h j v ∂μ) ^ m) / N ^ 2 := by
    have e (x) : f x * f x = (∑ i, ∑ j, coinTilt (h i) x * coinTilt (h j) x) / N ^ 2 := by
      simp only [hf]; rw [div_mul_div_comm, Finset.sum_mul_sum, sq]
    simp_rw [e]
    have tt (i j : ι) : Integrable (fun x => coinTilt (h i) x * coinTilt (h j) x) Q :=
      integrable_of_mem_Icc ((measurable_coinTilt (hh i) m).mul (measurable_coinTilt (hh j) m))
        (a := 0) (b := 2 ^ m * 2 ^ m) fun x =>
        ⟨mul_nonneg (coinTilt_nonneg (h1 i) x) (coinTilt_nonneg (h1 j) x),
          mul_le_mul (coinTilt_le (h1 i) x) (coinTilt_le (h1 j) x) (coinTilt_nonneg (h1 j) x)
            (by positivity)⟩
    rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => tt i j]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => tt i j]
    exact Finset.sum_congr rfl fun j _ => integral_coinTilt_mul_coinTilt (hh i) (h1 i) (hh j) (h1 j)
  rw [← second]
  have v0 : 0 ≤ ∫ x, (f x - 1) ^ 2 ∂Q := integral_nonneg fun x => sq_nonneg _
  have s9 : (1 / 3 : ℝ) ^ 2 ≤ (∫ x, (f x - 1) * (n x - 1 / 2) ∂Q) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) gap 2
  have := mul_le_mul_of_nonneg_left half v0
  rw [var] at this cs
  linarith

end BestPolicyValue.Causal.LogValue
