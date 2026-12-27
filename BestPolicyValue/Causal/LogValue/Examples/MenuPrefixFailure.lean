module

public import BestPolicyValue.Causal.LogValue.MenuPrefixFailureStatement
public import BestPolicyValue.Causal.LogValue.MenuAllocation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

/-! # Why the common menu size matters

With four records the second row alone costs 9/10. Every prefix in
decreasing order of target probability or of probability divided by
menu cost is more expensive. Both menus could individually benefit
from receiving the entire sample.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue.Examples

open Finset

/-- Neither of two natural orderings recovers the best subset. -/
theorem menuPrefixFailure : MenuPrefixFailure := by
  let k : Fin 2 → ℕ := fun i => if i = 0 then 2 else 1
  let q : Fin 2 → ℝ := fun i => if i = 0 then 4/5 else 1/5
  let A : Fin 2 → ℝ := fun i => (k i : ℝ) * (1 + Real.log (k i))
  have hA : A 0 < 4 := by
    norm_num [A, k]
    linarith [Real.log_two_lt_d9]
  have hc : 19/15 < menuLoad 2 (4/5) := by
    refine lt_of_pow_lt_pow_left₀ 3 (load_nonneg (by decide) _) ?_
    rw [load_cubed (by decide)]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hd : 1/3 < menuLoad 1 (1/5) := by
    refine lt_of_pow_lt_pow_left₀ 3 (load_nonneg (by decide) _) ?_
    rw [load_cubed (by decide)]
    norm_num
  have hsum : 8/5 < menuLoad 2 (4/5) + menuLoad 1 (1/5) := by linarith
  have hfull : 1 < menuSubsetCost 4 k q univ := by
    norm_num [menuSubsetCost, Fin.sum_univ_two, k, q]
    rw [lt_div_iff₀ (by norm_num)]
    apply Real.lt_sqrt_of_sq_lt
    have hcubed := pow_lt_pow_left₀ hsum (by norm_num) (show 3 ≠ 0 by decide)
    linarith
  have hfirst : 9/10 < menuSubsetCost 4 k q {0} := by
    rw [menuSubsetCost, show ({0} : Finset (Fin 2))ᶜ = {1} by decide,
      sum_singleton, sum_singleton]
    norm_num [k, q]
    have h : 7/5 < Real.sqrt (menuLoad 2 (4/5) ^ 3) := by
      apply Real.lt_sqrt_of_sq_lt
      have hcubed := pow_lt_pow_left₀ hc (by norm_num) (show 3 ≠ 0 by decide)
      linarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hfull⟩
  · constructor
    · intro i
      change 0 ≤ q i
      unfold q
      split <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · intro i
    change 0 < k i
    unfold k
    split <;> norm_num
  · intro i
    change A i < 4
    fin_cases i
    · exact hA
    · norm_num [A, k]
  · norm_num
  · change q 1 / A 1 < q 0 / A 0
    have hpos : 0 < A 0 := by norm_num [A, k]; positivity
    rw [lt_div_iff₀ hpos, show A 1 = 1 by norm_num [A, k]]
    norm_num [q]
    linarith
  · change menuSubsetCost 4 k q {1} = 9/10
    rw [menuSubsetCost, show ({1} : Finset (Fin 2))ᶜ = {0} by decide,
      sum_singleton, sum_singleton]
    have hs : Real.sqrt (menuLoad 1 (1/5) ^ 3 / 4) = 1/10 := by
      rw [load_cubed (by decide)]
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
      norm_num
    norm_num [k, q, hs]
  · intro S hS
    change 9/10 < menuSubsetCost 4 k q S
    have cases : ∀ R : Finset (Fin 2), R = ∅ ∨ R = {0} ∨ R = {1} ∨ R = univ := by decide
    rcases cases S with rfl | rfl | rfl | rfl
    · norm_num [menuSubsetCost, Fin.sum_univ_two, q]
    · exact hfirst
    · exact (hS rfl).elim
    · exact lt_trans (by norm_num) hfull

end BestPolicyValue.Causal.LogValue.Examples
