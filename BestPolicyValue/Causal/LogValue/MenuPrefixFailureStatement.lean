module

public import BestPolicyValue.Causal.LogValue.MenuSubsetStatement

@[expose] public section

/-! # A two-context obstruction to prefix search with unequal menus -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open Finset

/-- The target probabilities and their ratios to the menu costs both
strictly decrease. Each menu alone can be sampled enough to beat its cap.
Nevertheless the unique optimal subset consists of the second row. -/
def MenuPrefixFailure : Prop :=
  let k : Fin 2 → ℕ := fun i => if i = 0 then 2 else 1
  let q : Fin 2 → ℝ := fun i => if i = 0 then 4/5 else 1/5
  let A : Fin 2 → ℝ := fun i => (k i : ℝ) * (1 + Real.log (k i))
  IsProbVec q ∧ (∀ i, 0 < k i) ∧ (∀ i, A i < 4) ∧
    q 1 < q 0 ∧ q 1 / A 1 < q 0 / A 0 ∧
    menuSubsetCost 4 k q {1} = 9/10 ∧
    (∀ S : Finset (Fin 2), S ≠ {1} → 9/10 < menuSubsetCost 4 k q S) ∧
    1 < menuSubsetCost 4 k q univ

end BestPolicyValue.Causal.LogValue
