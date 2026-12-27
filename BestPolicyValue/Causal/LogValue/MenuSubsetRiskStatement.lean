module

public import BestPolicyValue.Causal.LogValue.MenuSubsetStatement
public import BestPolicyValue.Causal.LogValue.OptimalMenuDesignStatement

@[expose] public section

/-! # Minimax design risk in terms of a finite subset search -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory
open scoped ENNReal

/-- Least cost of any subset of contexts under the capped design criterion. -/
def menuDesignCost {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) : ℝ :=
  ⨅ S : Finset (Fin d), menuSubsetCost n k q S

/-- Every subset supplies a concrete logging distribution, including those
that put no mass on some contexts. The best subset controls the minimax
risk over all fixed logging laws up to constants under the width condition. -/
def MenuSubsetRisk : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (q : Fin d → ℝ), IsProbVec q →
    (∀ S : Finset (Fin d), ∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧
      (∀ x (a : Fin (k x)), μ.real {⟨x, a⟩} = menuSubsetMass k q S x / k x) ∧
      menuRisk μ q n ≤ ENNReal.ofReal (36 * menuSubsetCost n k q S ^ 2)) ∧
    optimalMenuRisk k q n ≤ ENNReal.ofReal (36 * menuDesignCost n k q ^ 2) ∧
    ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
    ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
      (∀ x, 2560000 * (L x : ℝ) ^ 3 ≤ (k x : ℝ) ^ (1 - ρ)) →
      ENNReal.ofReal (ρ * menuDesignCost n k q ^ 2 / 400) ≤ optimalMenuRisk k q n

end BestPolicyValue.Causal.LogValue
