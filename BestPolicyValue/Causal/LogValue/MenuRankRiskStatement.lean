module

public import BestPolicyValue.Causal.LogValue.HeterogeneousLowerStatement
public import BestPolicyValue.Causal.LogValue.MenuRiskStatement

@[expose] public section

/-! # Risk of a fixed log, in terms of sorted logging probabilities -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- Maximizing over all deterministic policies is the same as choosing maxima row by row. -/
def MenuValuePolicies : Prop :=
  ∀ {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)] (q : Fin d → ℝ), IsProbVec q →
  ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
    menuValue q κ =
      ⨆ π : (x : Fin d) → Fin (k x), ∑ x, q x * ∫ y, (y : ℝ) ∂κ ⟨x, π x⟩

/-- The fixed-law minimax risk lies between squared target-weighted sums of the
row radii. The upper estimate uses the midpoint for rows with a large radius.
A high maximizing rank or a missing cell permits a lower bound in terms of the
same upper radius on any subset of rows satisfying that condition. -/
def MenuRankRisk : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ], MenuSorted μ →
  ∀ (q : Fin d → ℝ), IsProbVec q →
  ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
    ENNReal.ofReal ((∑ x, q x * rowLower μ n (L x) x) ^ 2 / 100) ≤ menuRisk μ q n ∧
    menuRisk μ q n ≤ ENNReal.ofReal ((∑ x, q x * min (1/2) (6 * rowUpper μ n x)) ^ 2) ∧
    ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
    ∀ (S : Finset (Fin d)), (∀ x ∈ S, 0 < q x → WideMenu μ n (L x) ρ x) →
      ENNReal.ofReal (ρ * (∑ x ∈ S, q x * rowUpper μ n x) ^ 2 / 200) ≤ menuRisk μ q n

end BestPolicyValue.Causal.LogValue
