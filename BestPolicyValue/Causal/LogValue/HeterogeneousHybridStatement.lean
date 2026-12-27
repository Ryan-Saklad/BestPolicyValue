module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # Comparing two priors in each of a family of unequal menus

A marked action in row x increases the reward probability by M x. The two
priors may differ in each row. Their effect on the best value is weighted by
the target population. The price of testing them uses the logging frequencies.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

/-- Let H be the total possible increase in target value. If the difference of
the two prior means of the target exceeds twice C plus H times the sum of the
row testing bounds, every estimator has squared risk greater than C² somewhere.
The observation count is fixed and the estimator can have arbitrary randomized
real output. The witness uses only zero and one as outcomes. -/
def HeterogeneousHybridRisk : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    (q : Fin d → ℝ), IsProbVec q →
  ∀ (M b : Fin d → ℝ) {C : ℝ}, (∀ x, 0 ≤ M x ∧ M x ≤ 1/2) → (∀ x, 0 ≤ b x) →
    0 < ∑ x, q x * M x → 0 ≤ C →
  ∀ (p r : (x : Fin d) → (Fin (k x) → Bool) → ℝ),
    (∀ x, IsProbVec (p x)) → (∀ x, IsProbVec (r x)) →
    (∀ x, (∑ s, ∑ t, (p x s - r x s) * (p x t - r x t) *
      (1 + ∑ a, (4 * (M x) ^ 2 * μ.real {⟨x, a⟩}) *
        (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤ (b x) ^ 2) →
    2 * C + (∑ x, q x * M x) * (∑ x, b x) <
      ∑ x, q x * M x * ∑ s, (p x s - r x s) * (if ∃ a, s a = true then 1 else 0) →
  ∀ (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ) [IsMarkovKernel T],
    ∃ (κ : Kernel (Σ x, Fin (k x)) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
      ENNReal.ofReal (C ^ 2) < squaredError (logLaw μ id κ n) T (menuValue q κ)

end BestPolicyValue.Causal.LogValue
