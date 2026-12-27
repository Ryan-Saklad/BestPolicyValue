module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # Squared minimax risk for the best policy value at a fixed design -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- Worst squared risk over all response kernels on the unit interval,
minimized over all randomized real-valued estimators using n logged records.
The logging and target populations are fixed before choosing an estimator. -/
def menuRisk {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))
    (q : Fin d → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ, ⨅ _ : IsMarkovKernel T,
    ⨆ κ : Kernel (Σ x, Fin (k x)) I, ⨆ _ : IsMarkovKernel κ,
      squaredError (logLaw μ id κ n) T (menuValue q κ)

end BestPolicyValue.Causal.LogValue
