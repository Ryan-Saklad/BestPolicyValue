module

public import BestPolicyValue.Causal.LogValue.PolicyMoments
import Mathlib.Tactic

@[expose] public section

/-! # Overlap of two random good-action sets

When the second moment kernel is a power of one plus the nonnegative weight of
an intersection, its quadratic form is monotone in the absolute inclusion moments
and in the individual weights.
The reference vector is a product law, so its form is bounded by a binomial moment.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability
open Finset

variable {k : ℕ}

private def overlapForm (u : (Fin k → Bool) → ℝ) (c : Fin k → ℝ) (n : ℕ) (U : Finset (Fin k)) :=
  ∑ s, ∑ t, (u s * goodOn U s) * (u t * goodOn U t) *
    (1 + ∑ a, c a * (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n

private theorem overlapForm_zero (u : (Fin k → Bool) → ℝ) (c : Fin k → ℝ) (U : Finset (Fin k)) :
    overlapForm u c 0 U = (∑ s, u s * goodOn U s) ^ 2 := by
  simp only [overlapForm, pow_zero, mul_one, sq, sum_mul, mul_sum]
  rw [sum_comm]

private theorem overlapForm_succ (u : (Fin k → Bool) → ℝ) (c : Fin k → ℝ) (n : ℕ) (U : Finset (Fin k)) :
    overlapForm u c (n + 1) U = overlapForm u c n U +
      ∑ a, c a * overlapForm u c n (insert a U) := by
  let f (a : Fin k) (s t : Fin k → Bool) :=
    u s * goodOn (insert a U) s * (u t * goodOn (insert a U) t) *
    (1 + ∑ b, c b * (if s b = true ∧ t b = true then (1 : ℝ) else 0)) ^ n
  have hs : (∑ a, c a * overlapForm u c n (insert a U)) = ∑ s, ∑ t, ∑ a, c a * f a s t := by
    simp only [overlapForm, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_comm
  rw [hs]
  unfold overlapForm
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  let b (a : Fin k) := if s a = true ∧ t a = true then (1 : ℝ) else 0
  let z := 1 + ∑ a, c a * b a
  change u s * goodOn U s * (u t * goodOn U t) * z ^ (n + 1) =
    u s * goodOn U s * (u t * goodOn U t) * z ^ n + ∑ a, c a * f a s t
  rw [pow_succ, ← mul_assoc]
  set x := u s * goodOn U s * (u t * goodOn U t) * z ^ n
  change x * (1 + ∑ a, c a * b a) = _
  rw [mul_add, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  unfold x f z b
  rw [goodOn_insert, goodOn_insert]
  cases s a <;> cases t a <;> simp
  ring

private theorem overlapForm_le (u v : (Fin k → Bool) → ℝ) (D : ℝ)
    (hm : ∀ U, |D * ∑ s, u s * goodOn U s| ≤ ∑ s, v s * goodOn U s)
    {c : Fin k → ℝ} (hc : ∀ a, 0 ≤ c a) (n : ℕ) (U : Finset (Fin k)) :
    D ^ 2 * overlapForm u c n U ≤ overlapForm v c n U := by
  induction n generalizing U with
  | zero =>
    rw [overlapForm_zero, overlapForm_zero, ← mul_pow]
    exact sq_le_sq.2 ((hm U).trans (le_abs_self _))
  | succ n ih =>
    rw [overlapForm_succ, overlapForm_succ, mul_add, mul_sum]
    refine add_le_add (ih _) (sum_le_sum fun a _ => ?_)
    rw [mul_left_comm (D ^ 2) (c a)]
    exact mul_le_mul_of_nonneg_left (ih _) (hc a)

private theorem overlapForm_mono (u : (Fin k → Bool) → ℝ) (c : Fin k → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ a, 0 ≤ c a ∧ c a ≤ b)
    (n : ℕ) (U : Finset (Fin k)) :
    0 ≤ overlapForm u c n U ∧ overlapForm u c n U ≤ overlapForm u (fun _ => b) n U := by
  induction n generalizing U with
  | zero =>
    rw [overlapForm_zero, overlapForm_zero]
    exact ⟨sq_nonneg _, le_rfl⟩
  | succ n ih =>
    rw [overlapForm_succ, overlapForm_succ]
    exact ⟨add_nonneg (ih U).1 (sum_nonneg fun a _ => mul_nonneg (hc a).1 (ih _).1),
      add_le_add (ih U).2 (sum_le_sum fun a _ => mul_le_mul (hc a).2 (ih _).2 (ih _).1 hb)⟩

/-- Bounding every action's logging weight from above also bounds the signed
overlap quadratic form. The recurrence preserves order even for signed u. -/
theorem policy_overlap_mono (u : (Fin k → Bool) → ℝ) (c : Fin k → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ a, 0 ≤ c a ∧ c a ≤ b) (n : ℕ) :
    (∑ s, ∑ t, u s * u t * (1 + ∑ a, c a *
      (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
    (∑ s, ∑ t, u s * u t *
      (1 + b * (∑ a, if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) := by
  simpa only [overlapForm, goodOn, prod_empty, mul_one, mul_sum] using
    (overlapForm_mono u c hb hc n ∅).2

private theorem overlap_product_mean (R E : ℝ) :
    (∑ s : Fin k → Bool, ∑ t, goodSetLaw k R s * goodSetLaw k R t *
      ∏ a, if s a = true ∧ t a = true then E else 1) = (1 + R ^ 2 * (E - 1)) ^ k := by
  let f (b e : Bool) :=
    bernoulliVec R b * bernoulliVec R e * (if b = true ∧ e = true then E else 1)
  have he (s t : Fin k → Bool) : goodSetLaw k R s * goodSetLaw k R t *
      (∏ a, if s a = true ∧ t a = true then E else 1) = ∏ a, f (s a) (t a) := by
    simp only [goodSetLaw, tensor, f, prod_mul_distrib]
  have hinner (s : Fin k → Bool) :
      (∑ t : Fin k → Bool, ∏ a, f (s a) (t a)) = ∏ a, ∑ e, f (s a) e :=
    (Fintype.prod_sum (fun a => f (s a))).symm
  have hval : ∑ b, ∑ e, f b e = 1 + R ^ 2 * (E - 1) := by
    simp [f, bernoulliVec]
    ring
  simp_rw [he, hinner]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun b => ∑ e, f b e)]
  simp only [hval, prod_const, card_univ, Fintype.card_fin]

private theorem overlapForm_ref {R c : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) (hc : 0 ≤ c) (n : ℕ) :
    overlapForm (goodSetLaw k R) (fun _ => c) n ∅ ≤ Real.exp (k * (R ^ 2 * (Real.exp (n * c) - 1))) := by
  let E := Real.exp (n * c)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hp : IsProbVec (goodSetLaw k R) := goodSetLaw_prob hR hR'
  have he (s t : Fin k → Bool) :
      (1 + c * (∑ a, if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n ≤
      ∏ a, if s a = true ∧ t a = true then E else 1 := by
    let b (a : Fin k) := if s a = true ∧ t a = true then (1 : ℝ) else 0
    have hb : 0 ≤ ∑ a, b a := sum_nonneg fun _ _ => by unfold b; split <;> norm_num
    calc
      _ ≤ Real.exp (c * ∑ a, b a) ^ n := by
        apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hc hb))
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = _ := by
        rw [← Real.exp_nat_mul, mul_sum, mul_sum, Real.exp_sum]
        apply prod_congr rfl
        intro a _
        unfold b E
        split <;> simp
  simp only [overlapForm, goodOn, prod_empty, mul_one, ← mul_sum]
  calc
    _ ≤ ∑ s, ∑ t, goodSetLaw k R s * goodSetLaw k R t *
          ∏ a, if s a = true ∧ t a = true then E else 1 :=
      sum_le_sum fun s _ => sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (he s t) (mul_nonneg (hp.nonneg s) (hp.nonneg t))
    _ = (1 + R ^ 2 * (E - 1)) ^ k := overlap_product_mean R E
    _ ≤ Real.exp (R ^ 2 * (E - 1)) ^ k := by
      apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hE)))
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := (Real.exp_nat_mul _ _).symm

/-- A signed mass on good-action sets with scaled inclusion moments bounded by those at
common rate R has controlled quadratic form for every sample size n. -/
theorem policy_overlap_le (u : (Fin k → Bool) → ℝ) (D : ℝ) {R c : ℝ}
    (hR : 0 ≤ R) (hR' : R ≤ 1) (hc : 0 ≤ c)
    (hm : ∀ U, |D * ∑ s, u s * goodOn U s| ≤ R ^ U.card) (n : ℕ) :
    D ^ 2 * (∑ s, ∑ t, u s * u t *
      (1 + c * (∑ a, if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
      Real.exp (k * (R ^ 2 * (Real.exp (n * c) - 1))) := by
  have h := (overlapForm_le u (goodSetLaw k R) D
    (fun U => by rw [goodOn_mean]; exact hm U) (fun _ => hc) n ∅).trans (overlapForm_ref hR hR' hc n)
  simpa only [overlapForm, goodOn, prod_empty, mul_one, ← mul_sum] using h

end BestPolicyValue.Causal.LogValue
