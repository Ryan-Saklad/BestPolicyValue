module

public import BestPolicyValue.Causal.LogValue.MenuRiskStatement
public import BestPolicyValue.Causal.LogValue.HeterogeneousUpperStatement

@[expose] public section

/-! # The limiting value of minimax squared risk for fixed logged menus -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Filter Topology
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal

/-- When the menus, logging probabilities and target population are fixed,
the limiting minimax risk equals one quarter of the squared target mass of
rows with at least one unobserved action. -/
def MenuRiskLimit : Prop :=
  ∀ {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ] (q : Fin d → ℝ),
    IsProbVec q → Tendsto (menuRisk μ q) atTop
      (𝓝 (ENNReal.ofReal ((missingMenuMass μ q / 2) ^ 2)))

/-- If every row of positive target mass has a missing action, the risk is
exactly one quarter at every log size. With no records the same risk holds for
every design. -/
def MenuRiskQuarter : Prop :=
  ∀ {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ] (q : Fin d → ℝ),
    IsProbVec q → ∀ n, n = 0 ∨ missingMenuMass μ q = 1 →
      menuRisk μ q n = ENNReal.ofReal (1/4)

end BestPolicyValue.Causal.LogValue
