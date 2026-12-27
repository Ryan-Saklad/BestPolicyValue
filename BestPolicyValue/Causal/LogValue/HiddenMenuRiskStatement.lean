module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # The cost of leaving a set of actions unobserved

For fixed-policy value, the missing-subset bound is the first assertion of
Theorem 1 in Li, Munos and Szepesvári (AISTATS 2015, PMLR 38, p. 610).
For the best policy value the relevant target mass is the weight of every
context with at least one action in the set.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

open Classical in
/-- Target mass of the rows in which an action in E is available. -/
def menuCoverage {d : ℕ} {k : Fin d → ℕ} (q : Fin d → ℝ) (E : Set (Σ x, Fin (k x))) : ℝ :=
  ∑ x, q x * (if ∃ a, (⟨x, a⟩ : Σ x, Fin (k x)) ∈ E then 1 else 0)

/-- Every randomized estimator has squared error at least a quarter of the
squared covered target mass times the probability of missing the whole set.
This holds for every set of cells, including cells of zero logging mass. -/
def HiddenMenuRisk : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    (q : Fin d → ℝ), IsProbVec q →
  ∀ (E : Set (Σ x, Fin (k x))) (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ)
    [IsMarkovKernel T], ∃ κ : Kernel (Σ x, Fin (k x)) I,
    IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
    ENNReal.ofReal (menuCoverage q E ^ 2 * (1 - μ.real E) ^ n / 4) ≤
      squaredError (logLaw μ id κ n) T (menuValue q κ)

end BestPolicyValue.Causal.LogValue
