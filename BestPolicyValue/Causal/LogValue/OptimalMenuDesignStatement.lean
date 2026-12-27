module

public import BestPolicyValue.Causal.LogValue.MenuDesignLowerStatement
public import BestPolicyValue.Causal.LogValue.MenuRiskStatement

@[expose] public section

/-! # Minimax choice of a fixed design for the value of the best policy

The statistician chooses a logging law over all available context--action pairs
before any responses are observed. The target population may differ from the
logging population. Each of n observations uses a fresh independent draw.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory
open scoped ENNReal

/-- Minimax squared risk optimized over all fixed joint logging distributions. -/
def optimalMenuRisk {d : ℕ} (k : Fin d → ℕ) (q : Fin d → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ μ : Measure (Σ x, Fin (k x)), ⨅ _ : IsProbabilityMeasure μ, menuRisk μ q n

/-- At the positive balance scale, sample contexts with the clipped allocation and
sample actions uniformly within a context. This gives a risk bound for all menus.
In wide menus the lower bound applies to every fixed design and every estimator. -/
def OptimalMenuDesign : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (q : Fin d → ℝ), IsProbVec q →
    (∃! t, MenuBalance n k q t) ∧
    ∀ t, MenuBalance n k q t →
      (∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧
        (∀ x (a : Fin (k x)), μ.real {⟨x, a⟩} = balancedMenuMass n k q t x / k x) ∧
        menuRisk μ q n ≤ ENNReal.ofReal (36 * (n * t ^ 3) ^ 2)) ∧
      optimalMenuRisk k q n ≤ ENNReal.ofReal (36 * (n * t ^ 3) ^ 2) ∧
      ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        (∀ x, 2560000 * (L x : ℝ) ^ 3 ≤ (k x : ℝ) ^ (1 - ρ)) →
        ENNReal.ofReal (ρ * (23 / 27 * (n * t ^ 3)) ^ 2 / 400) ≤ optimalMenuRisk k q n

end BestPolicyValue.Causal.LogValue
