module

public import BestPolicyValue.Causal.LogValue.ManyPlansStatement

@[expose] public section

/-! # Estimating the value of the best policy with many actions

The log records a uniformly drawn situation and action, then a binary outcome.
The estimator can randomize. It only has to report the mean under the best plan.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- Scale of the lower bound with d situations, k actions and L matched moments.
Take L to be the ceiling of 4 log(32d). -/
def policyScale (d k L : ℕ) : ℝ :=
  d * k * Real.log (1 + k / (1280000 * (L : ℝ) ^ 3))

/-- If k is at least 800 L², a uniformly accurate method with success probability 19/20
needs more than policyScale / (256 ε²) records. -/
def LargeMenuCost : Prop :=
  ∀ {d k L n : ℕ} [NeZero d] [NeZero k], 1 ≤ L →
    32 * (d : ℝ) ≤ Real.exp (L / 4) → 800 * L ^ 2 ≤ k →
  ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 16 →
  ∀ (T : Kernel (Fin n → (Fin d × Fin k) × I) ℝ) [IsMarkovKernel T],
    (∀ (κ : Kernel (Fin d × Fin k) I) [IsMarkovKernel κ], (∀ v, κ v {0, 1} = 1) →
      ENNReal.ofReal (19 / 20) ≤
        ∫⁻ x, T x {t | |t - bestValue κ| ≤ ε} ∂logLaw (actionLaw d k) id κ n) →
      policyScale d k L / (256 * ε ^ 2) < n

/-- For every estimator there is a binary outcome rule where its mean squared error
exceeds one hundredth of the truncated scale per record. -/
def LargeMenuRisk : Prop :=
  ∀ {d k L n : ℕ} [NeZero d] [NeZero k], 1 ≤ L →
    32 * (d : ℝ) ≤ Real.exp (L / 4) → 800 * L ^ 2 ≤ k → 0 < n →
  ∀ (T : Kernel (Fin n → (Fin d × Fin k) × I) ℝ) [IsMarkovKernel T],
    ∃ (κ : Kernel (Fin d × Fin k) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
      ENNReal.ofReal (min 1 (policyScale d k L / n) / 100) <
        squaredError (logLaw (actionLaw d k) id κ n) T (bestValue κ)

end BestPolicyValue.Causal.LogValue
