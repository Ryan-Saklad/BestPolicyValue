module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # A logging design with prescribed context frequencies -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

/-- Any allocation of logging probability to contexts, including allocations
with zero entries, can be spread evenly across the actions of each menu.
The resulting law admits a policy value estimate for every target population.
The method may use the allocation and the target but not the outcome kernel. -/
def UniformMenuDesign : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
    ∀ m : Fin d → ℝ, IsProbVec m →
    ∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧ MenuSorted μ ∧
      (∀ (x : Fin d) (a : Fin (k x)), μ.real {⟨x, a⟩} = m x / k x) ∧
      ∀ q : Fin d → ℝ, IsProbVec q →
      ∃ T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ, IsMarkovKernel T ∧
        ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
          squaredError (logLaw μ id κ n) T (menuValue q κ) ≤
            ENNReal.ofReal (36 * (∑ x, q x *
              cellNoise n (m x / k x) (1 + Real.log (k x))) ^ 2)

end BestPolicyValue.Causal.LogValue
