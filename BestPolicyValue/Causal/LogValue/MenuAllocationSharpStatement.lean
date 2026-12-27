module

public import BestPolicyValue.Causal.LogValue.MenuAllocationStatement

@[expose] public section

/-! # Attainment of the approximation factor in the allocation objective -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)

/-- On a two-context instance with nine records the balanced allocation has
exactly 27/23 times the least possible exposure. This compares exposure radii,
independently of the constants relating them to statistical risk. -/
def MenuAllocationSharp : Prop :=
  ∃ (k : Fin 2 → ℕ) (q m : Fin 2 → ℝ) (t : ℝ),
    (∀ x, 0 < k x) ∧ IsProbVec q ∧ IsProbVec m ∧ MenuBalance 9 k q t ∧
    IsProbVec (balancedMenuMass 9 k q t) ∧ 0 < menuExposure 9 k q m ∧
    menuExposure 9 k q (balancedMenuMass 9 k q t) = (27 / 23) * menuExposure 9 k q m ∧
    ∀ w, IsProbVec w → menuExposure 9 k q m ≤ menuExposure 9 k q w

end BestPolicyValue.Causal.LogValue
