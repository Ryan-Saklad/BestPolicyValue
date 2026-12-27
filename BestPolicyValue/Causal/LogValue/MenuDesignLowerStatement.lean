module

public import BestPolicyValue.Causal.LogValue.MenuAllocationStatement

@[expose] public section

/-! # A cost for every fixed design with a given context distribution

The action labels need no special ordering. In each row at least half the actions
have logging probability at most twice the within-row average. In wide menus those
actions force a contribution on the scale of the uniform within-row design.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- The logging frequency of each context. -/
def menuPopulation {d : ℕ} {k : Fin d → ℕ}
    (μ : Measure (Σ x, Fin (k x))) (x : Fin d) : ℝ :=
  ∑ a : Fin (k x), μ.real {⟨x, a⟩}

/-- If all menus are large relative to the required testing levels, every
randomized report incurs a loss governed by the logging context frequencies.
The action probabilities and the target population remain arbitrary. -/
def MenuDesignLower : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ (q : Fin d → ℝ), IsProbVec q →
  ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
  ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
    (∀ x, 2560000 * (L x : ℝ) ^ 3 ≤ (k x : ℝ) ^ (1 - ρ)) →
  ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ) [IsMarkovKernel T],
    ∃ (κ : Kernel (Σ x, Fin (k x)) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
      ENNReal.ofReal (ρ * menuExposure n k q (menuPopulation μ) ^ 2 / 400) ≤
        squaredError (logLaw μ id κ n) T (menuValue q κ)

end BestPolicyValue.Causal.LogValue
