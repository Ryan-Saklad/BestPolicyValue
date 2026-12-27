module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # Lower bounds for policy value with unequal logging probabilities

The levels L may differ across contexts. The squared risk is at least a constant
times the square of a weighted sum of row uncertainties. In the second bound one
can count just the rows where a high rank controls the upper bound and the rows
where the best value is partially identified.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- A single logarithmic rank controls both sides if a maximizing upper rank
either corresponds to a missing cell or is large compared with L cubed. -/
def WideMenu {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))
    (n L : ℕ) (ρ : ℝ) (x : Fin d) : Prop :=
  ∃ a : Fin (k x),
    rowUpper μ n x = cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)) ∧
    (μ.real {⟨x, a⟩} = 0 ∨ 1280000 * (L : ℝ) ^ 3 ≤ ((a.val : ℝ) + 1) ^ (1 - ρ))

/-- The best prefix from every row contributes to the same scalar estimation problem.
All samples are drawn under μ, whereas q gives target context weights. -/
def HeterogeneousLower : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ], MenuSorted μ →
  ∀ (q : Fin d → ℝ), IsProbVec q →
  ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
  ∀ (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ) [IsMarkovKernel T],
    ∃ (κ : Kernel (Σ x, Fin (k x)) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
      ENNReal.ofReal ((∑ x, q x * rowLower μ n (L x) x) ^ 2 / 100) ≤
        squaredError (logLaw μ id κ n) T (menuValue q κ)

/-- The row upper bounds from any subcollection with a qualifying rank add
before squaring. Taking all rows gives the comparison to the full upper bound. -/
def HeterogeneousWide : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ], MenuSorted μ →
  ∀ (q : Fin d → ℝ), IsProbVec q →
  ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
  ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
  ∀ (S : Finset (Fin d)), (∀ x ∈ S, 0 < q x → WideMenu μ n (L x) ρ x) →
  ∀ (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ) [IsMarkovKernel T],
    ∃ (κ : Kernel (Σ x, Fin (k x)) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
      ENNReal.ofReal (ρ * (∑ x ∈ S, q x * rowUpper μ n x) ^ 2 / 200) ≤
        squaredError (logLaw μ id κ n) T (menuValue q κ)

end BestPolicyValue.Causal.LogValue
