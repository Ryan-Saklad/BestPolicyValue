module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # Choosing the logging population by a scalar balance equation

The target population q is known before logging. Each selected context receives
a uniformly random action in its own menu. The sampling rule below clips the
usual two-thirds power of the population frequency when a row is too costly.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)

variable {d : ℕ}

/-- Cube root of the squared population weight times the menu sampling cost. -/
def menuLoad (k : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2 * k * (1 + Real.log k)) ^ ((3 : ℝ)⁻¹)

/-- Total target uncertainty at scale t. -/
def menuProfile (k : Fin d → ℕ) (q : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ x, min (q x) (t * menuLoad (k x) (q x))

/-- The positive solution sets the total uncertainty equal to n times its cubed scale. -/
def MenuBalance (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ (n : ℝ) * t ^ 3 = menuProfile k q t

/-- Fraction of the log assigned to one row at a given positive balance scale. -/
def balancedMenuMass (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) (t : ℝ) (x : Fin d) : ℝ :=
  min (q x) (t * menuLoad (k x) (q x)) / (n * t ^ 3)

/-- Aggregate sampling radius for a given set of row frequencies m, spreading
each row's mass evenly over its actions. The convention at zero mass is one. -/
def menuExposure (n : ℕ) (k : Fin d → ℕ) (q m : Fin d → ℝ) : ℝ :=
  ∑ x, q x * cellNoise n (m x / k x) (1 + Real.log (k x))

/-- The balance scale exists uniquely. Its allocation controls the aggregate
radius within 27/23 of the best allocation, for all finite sample sizes. -/
def MenuAllocation : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (q : Fin d → ℝ), IsProbVec q →
    (∃! t, MenuBalance n k q t) ∧
    ∀ t, MenuBalance n k q t →
      IsProbVec (balancedMenuMass n k q t) ∧
      menuExposure n k q (balancedMenuMass n k q t) ≤ n * t ^ 3 ∧
      ∀ m, IsProbVec m → 23 / 27 * (n * t ^ 3) ≤ menuExposure n k q m

end BestPolicyValue.Causal.LogValue
