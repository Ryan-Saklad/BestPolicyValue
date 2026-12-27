module

public import BestPolicyValue.Causal.LogValue.HeterogeneousHybridStatement
public import BestPolicyValue.Causal.LogValue.PolicyHybridTest

@[expose] public section

/-! # A weighted lower bound for the best policy value

Compare two priors for every context, holding the rest of the table fixed.
The value gap in a row is weighted by the target frequency and improvement in
that row. The test bound uses the logging mass of the actions in both masks.

The comparison of prior biases by a likelihood second moment follows Cai and
Low (2011), Section 2, DOI 10.1214/10-AOS849. Gill, Kim, Bu and Bu (2026),
Appendix A.2, DOI 10.5281/zenodo.25402800, compare one latent row at a time
for pass@k. Here the rows can differ in menu size, observation frequencies,
target weight, improvement size and the two priors.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

section Table

variable {d : ℕ} {k : Fin d → ℕ}

private def maskHit {j : ℕ} (s : Fin j → Bool) : ℝ := if ∃ a, s a = true then 1 else 0

private def menuGain (q M : Fin d → ℝ) (u : (x : Fin d) → Fin (k x) → Bool) : ℝ :=
  ∑ x, q x * M x * maskHit (u x)

private def menuSignal (M : Fin d → ℝ) (u : (x : Fin d) → Fin (k x) → Bool)
    (v : Σ x, Fin (k x)) : ℝ :=
  if u v.1 v.2 = true then 2 * M v.1 else 0

private theorem menuSignal_bound {M : Fin d → ℝ} (hM : ∀ x, 0 ≤ M x ∧ M x ≤ 1/2)
    (u : (x : Fin d) → Fin (k x) → Bool) (v : Σ x, Fin (k x)) :
    |menuSignal M u v| ≤ 1 := by
  unfold menuSignal
  split
  · rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hM v.1).1)]
    linarith [(hM v.1).2]
  · simp

private theorem menuGain_bounds {q M : Fin d → ℝ} (hq : IsProbVec q)
    (hM : ∀ x, 0 ≤ M x ∧ M x ≤ 1/2) (u : (x : Fin d) → Fin (k x) → Bool) :
    0 ≤ menuGain q M u ∧ menuGain q M u ≤ ∑ x, q x * M x := by
  have nn (x) := mul_nonneg (hq.1 x) (hM x).1
  constructor
  · refine Finset.sum_nonneg fun x _ => mul_nonneg (nn x) ?_
    unfold maskHit; split <;> simp
  · refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (nn x) ?_
    unfold maskHit; split <;> simp

private theorem menuGain_update (q M : Fin d → ℝ)
    (u : (x : Fin d) → Fin (k x) → Bool) (x : Fin d)
    {p r : (Fin (k x) → Bool) → ℝ} (hp : IsProbVec p) (hr : IsProbVec r) :
    ∑ s, (p s - r s) * menuGain q M (Function.update u x s) =
      q x * M x * ∑ s, (p s - r s) * maskHit s := by
  let c := ∑ j ∈ Finset.univ.erase x, q j * M j * maskHit (u j)
  have eq (s : Fin (k x) → Bool) :
      menuGain q M (Function.update u x s) = q x * M x * maskHit s + c := by
    unfold menuGain
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [eq, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hp.2, hr.2, sub_self, zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

/-- At least one marked action attains the indicated improvement if there is
any mark. A row without marks has value one half. -/
private theorem menuValue_marked [∀ x, NeZero (k x)] {q M : Fin d → ℝ} (hq : IsProbVec q)
    (hM : ∀ x, 0 ≤ M x ∧ M x ≤ 1/2) (u : (x : Fin d) → Fin (k x) → Bool) :
    menuValue q (coinRule (menuSignal M u)) = 1/2 + menuGain q M u := by
  have hm : Measurable (menuSignal M u) := measurable_of_finite _
  have row (x : Fin d) :
      (⨆ a : Fin (k x), ∫ y, (y : ℝ) ∂coinRule (menuSignal M u) ⟨x, a⟩) =
      1/2 + M x * maskHit (u x) := by
    simp only [integral_coinRule hm (menuSignal_bound hM u)]
    by_cases e : ∃ a, u x a = true
    · obtain ⟨a, ha⟩ := e
      have hit : maskHit (u x) = 1 := by simp [maskHit, show ∃ b, u x b = true from ⟨a, ha⟩]
      rw [hit, mul_one]
      refine le_antisymm (ciSup_le fun b => ?_) (le_trans (le_of_eq ?_)
        (le_ciSup (Set.finite_range _).bddAbove a))
      · by_cases hb : u x b = true <;> simp [menuSignal, hb] <;> linarith [(hM x).1]
      · simp [menuSignal, ha]; ring
    · simp [menuSignal, maskHit, not_exists.mp e]
  simp only [menuValue, row, mul_add, ← mul_assoc, Finset.sum_add_distrib, menuGain]
  rw [← Finset.sum_mul, hq.2, one_mul]

/-- Outside the current row both models have the same coin law. The overlap
kernel in the row is determined by the logging mass of the common marks. -/
private theorem menu_test_bound (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    {M : Fin d → ℝ} (hM : ∀ x, 0 ≤ M x ∧ M x ≤ 1/2)
    (u : (x : Fin d) → Fin (k x) → Bool) (x : Fin d)
    {n : ℕ} {f : (Fin n → (Σ x, Fin (k x)) × I) → ℝ} (hf : Measurable f)
    (hf1 : ∀ z, |f z| ≤ 1) (w : (Fin (k x) → Bool) → ℝ) :
    (∑ s, w s * ∫ z, f z ∂logLaw μ id
      (coinRule (menuSignal M (Function.update u x s))) n) ^ 2 ≤
    ∑ s, ∑ t, w s * w t * (1 + ∑ a, (4 * (M x) ^ 2 * μ.real {⟨x, a⟩}) *
      (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n := by
  let blank : (i : Fin d) → Fin (k i) → Bool := fun _ _ => false
  let a := menuSignal M (Function.update u x (blank x))
  let b (s : Fin (k x) → Bool) := menuSignal M (Function.update blank x s)
  have ha (v) : |a v| ≤ 1 := menuSignal_bound hM _ _
  have hb (s v) : |b s v| ≤ 1 := menuSignal_bound hM _ _
  have disj (s v) : a v = 0 ∨ b s v = 0 := by
    rcases v with ⟨j, i⟩
    by_cases e : j = x
    · subst j; simp [a, menuSignal, blank]
    · simp [b, menuSignal, blank, e]
  have sig (s) : menuSignal M (Function.update u x s) = a + b s := by
    funext v
    rcases v with ⟨j, i⟩
    by_cases e : j = x
    · subst j; simp [a, b, menuSignal, blank]
    · simp [a, b, menuSignal, blank, e]
  have prod (s t) : (∫ v, b s v * b t v ∂μ) =
      ∑ i, (4 * (M x) ^ 2 * μ.real {⟨x, i⟩}) *
        (if s i = true ∧ t i = true then (1 : ℝ) else 0) := by
    rw [integral_fintype .of_finite, Fintype.sum_sigma, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hs : s i = true <;> by_cases ht : t i = true <;>
        simp [b, menuSignal, hs, ht, smul_eq_mul]
      ring
    · intro j _ hji; simp [b, menuSignal, blank, hji]
    · simp
  simp_rw [sig, ← prod]
  exact coin_signed_test_sq_le_gram (measurable_of_finite _) ha
    (fun _ => measurable_of_finite _) hb disj hf hf1 w

end Table

/-- Each context contributes its weighted value gap, less the full scale H
times the change a bounded test can see in that context. These contributions
must fit in the range of the bias of the clipped estimate. -/
theorem heterogeneousHybridRisk : HeterogeneousHybridRisk := by
  intro d n k _ μ _ q hq M b C hM hb hH hC p r hp hr hgram gap T _
  by_contra no
  let H := ∑ x, q x * M x
  change 0 < H at hH
  obtain ⟨f, fm, f01, htest⟩ := exists_normalized_policy_test T (1/2) hH
  let S (u : (x : Fin d) → Fin (k x) → Bool) :=
    ∫ z, f z ∂logLaw μ id (coinRule (menuSignal M u)) n
  let F (u : (x : Fin d) → Fin (k x) → Bool) := menuGain q M u - H * S u
  have bias (u) : |F u| ≤ C := by
    have hm : Measurable (menuSignal M u) := measurable_of_finite _
    have hu := menuSignal_bound hM u
    have := isMarkovKernel_coinRule hm hu
    let κ := coinRule (menuSignal M u)
    let P := logLaw μ id κ n
    have le : squaredError P T (menuValue q κ) ≤ ENNReal.ofReal (C ^ 2) :=
      le_of_not_gt fun h => no ⟨κ, inferInstance, coinRule_yes_no hm hu, h⟩
    have gain := menuGain_bounds hq hM u
    have hy : menuGain q M u / H ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg gain.1 hH.le, (div_le_iff₀ hH).mpr (by rw [one_mul]; exact gain.2)⟩
    have risk := (htest P hy).2
    rw [mul_div_cancel₀ _ hH.ne', ← menuValue_marked hq hM u] at risk
    have bnd := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp (risk.trans le)
    rw [mul_sub, mul_div_cancel₀ _ hH.ne', sq_le_sq, abs_of_nonneg hC, abs_sub_comm] at bnd
    exact bnd
  let D (x : Fin d) := q x * M x * ∑ s, (p x s - r x s) * maskHit s
  have step (x : Fin d) (_ : x ∈ Finset.univ) (u : (i : Fin d) → Fin (k i) → Bool) :
      D x - H * b x ≤ ∑ s, (p x s - r x s) * F (Function.update u x s) := by
    have bnd := (menu_test_bound μ hM u x fm
      (fun z => by rw [abs_of_nonneg (f01 z).1]; exact (f01 z).2)
      (fun s => p x s - r x s)).trans (hgram x)
    have ub : (∑ s, (p x s - r x s) * S (Function.update u x s)) ≤ b x :=
      (le_abs_self _).trans ((sq_le_sq.mp bnd).trans_eq (abs_of_nonneg (hb x)))
    simp only [F, mul_sub, Finset.sum_sub_distrib, menuGain_update q M u x (hp x) (hr x)]
    refine sub_le_sub_left ?_ _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ub hH.le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  have h := weighted_coordinate_gap_le_range hp hr Finset.univ
    (t := fun x => D x - H * b x)
    (fun u => (abs_le.mp (bias u)).1) (fun u => (abs_le.mp (bias u)).2) step
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  change 2 * C + H * (∑ x, b x) < ∑ x, D x at gap
  linarith

/-- A uniform prior gap and a summable testing budget yield a lower bound
at one fifth of the full weighted improvement. When that improvement vanishes,
any binary response rule witnesses the weak bound. -/
theorem hetero_hybrid_risk {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    (q : Fin d → ℝ) (hq : IsProbVec q) (M b : Fin d → ℝ)
    (hM : ∀ x, 0 ≤ M x ∧ M x ≤ 1/2)
    (hb : ∀ x, 0 ≤ b x) (hbs : ∑ x, b x ≤ 1/32)
    (p r : (x : Fin d) → (Fin (k x) → Bool) → ℝ)
    (hp : ∀ x, IsProbVec (p x)) (hr : ∀ x, IsProbVec (r x))
    (hgap : ∀ x, (7 : ℝ) / 16 ≤ ∑ s, (p x s - r x s) * (if ∃ a, s a = true then 1 else 0))
    (hgram : ∀ x, (∑ s, ∑ t, (p x s - r x s) * (p x t - r x t) *
      (1 + ∑ a, (4 * (M x) ^ 2 * μ.real {⟨x, a⟩}) *
        (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤ (b x) ^ 2)
    (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ) [IsMarkovKernel T] :
    ∃ (κ : Kernel (Σ x, Fin (k x)) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
      ENNReal.ofReal ((∑ x, q x * M x) ^ 2 / 25) ≤
        squaredError (logLaw μ id κ n) T (menuValue q κ) := by
  let H := ∑ x, q x * M x
  have nn (x) := mul_nonneg (hq.1 x) (hM x).1
  have nonneg : 0 ≤ H := Finset.sum_nonneg fun x _ => nn x
  rcases nonneg.eq_or_lt with h0 | hH
  · let u : (x : Fin d) → Fin (k x) → Bool := fun _ _ => false
    have hm : Measurable (menuSignal M u) := measurable_of_finite _
    have hu := menuSignal_bound hM u
    refine ⟨coinRule (menuSignal M u), isMarkovKernel_coinRule hm hu, coinRule_yes_no hm hu, ?_⟩
    change ENNReal.ofReal (H ^ 2 / 25) ≤ _
    rw [← h0]
    simp
  have gap : 2 * (H/5) + H * (∑ x, b x) <
      ∑ x, q x * M x * ∑ s, (p x s - r x s) * (if ∃ a, s a = true then 1 else 0) := by
    calc
      _ < H * (7/16) := by linarith [mul_le_mul_of_nonneg_left hbs hH.le]
      _ = ∑ x, q x * M x * (7/16) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgap x) (nn x)
  obtain ⟨κ, hκ, hbin, hrisk⟩ := heterogeneousHybridRisk μ q hq M b hM hb hH
    (C := H/5) (by positivity) p r hp hr hgram gap T
  refine ⟨κ, hκ, hbin, ?_⟩
  change ENNReal.ofReal (H ^ 2 / 25) ≤ _
  rw [show H ^ 2 / 25 = (H/5) ^ 2 by ring]
  exact hrisk.le

end BestPolicyValue.Causal.LogValue
