module

public import BestPolicyValue.Causal.LogValue.LeastErrorStatement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn

@[expose] public section

/-! # Statement: the best of many plans

There are `d` equally frequent situations and `k` actions, each drawn with probability `1 / k`. A
plan names one action for each situation, so there are `k ^ d` plans. Wanted is only the mean of the
outcome under the best plan. `BestPlanCost` says that the number of records that one needs grows
with the logarithm of the number of plans.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- The law of the situation and the action in the data. All pairs have the same probability. -/
def actionLaw (d k : ℕ) : Measure (Fin d × Fin k) := uniformOn Set.univ

/-- The law of the situation and the action under the plan `z`, which takes the action `z s` in the
situation `s`. -/
def planLaw {d k : ℕ} (z : Fin d → Fin k) : Measure (Fin d × Fin k) :=
  (uniformOn Set.univ).map fun s => (s, z s)

/-- The mean of the outcome under the best plan. -/
def bestValue {d k : ℕ} (κ : Kernel (Fin d × Fin k) I) : ℝ :=
  ⨆ z : Fin d → Fin k, planValue (planLaw z) κ

/-- **The best of many plans.** The ratio is at most `k` for each plan. Suppose that a method tells
the mean of the outcome under the best plan to within `ε < 1/4` with probability at least `2/3`,
for each rule whose outcomes are `0` and `1`. Then it needs more than `k log J / (32 ε²)` records,
where `J` is the number of plans. The method may use a random draw of its own. -/
def BestPlanCost : Prop :=
  ∀ d k : ℕ, 0 < d → 9 * d ^ 2 ≤ k →
    (∀ z : Fin d → Fin k,
      IsRatio (actionLaw d k) (planLaw z) fun v => if v.2 = z v.1 then (k : ℝ≥0∞) else 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ m : ℕ,
    ∀ (T : Kernel (Fin m → (Fin d × Fin k) × I) ℝ) [IsMarkovKernel T],
      (∀ (κ : Kernel (Fin d × Fin k) I) [IsMarkovKernel κ], (∀ v, κ v {0, 1} = 1) →
        ENNReal.ofReal (2 / 3) ≤
          ∫⁻ x, T x {t | |t - bestValue κ| ≤ ε} ∂logLaw (actionLaw d k) id κ m) →
      k * Real.log (Fintype.card (Fin d → Fin k)) / (32 * ε ^ 2) < m

end BestPolicyValue.Causal.LogValue
