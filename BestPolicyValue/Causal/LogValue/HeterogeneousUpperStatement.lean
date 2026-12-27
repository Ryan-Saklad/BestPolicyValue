module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement

@[expose] public section

/-! # Estimating the value of a contextual menu from a heterogeneous log -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

variable {d n : ℕ} {k : Fin d → ℕ}

/-- The observed outcome in one specified cell, or zero elsewhere. -/
def menuReward (c : Σ x, Fin (k x)) (r : (Σ x, Fin (k x)) × I) : ℝ :=
  if r.1 = c then (r.2 : ℝ) else 0

/-- The inverse probability estimate in one cell, taken to be zero if the
logging probability of this cell is zero. -/
def menuScore (μ : Measure (Σ x, Fin (k x))) (c : Σ x, Fin (k x))
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  (μ.real {c})⁻¹ / n * ∑ i, menuReward c (D i)

/-- Largest estimated mean in a row, clipped at one. -/
def menuRowEstimate (μ : Measure (Σ x, Fin (k x))) (x : Fin d)
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  min 1 (⨆ a : Fin (k x), menuScore μ ⟨x, a⟩ D)

/-- Average the estimated row maxima under the target population. -/
def menuEstimate (μ : Measure (Σ x, Fin (k x))) (q : Fin d → ℝ)
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  ∑ x, q x * menuRowEstimate μ x D

/-- One explicit estimator works for every outcome law on the unit interval.
The logging law may have zero cells and the menus may differ in size.
Every ordering gives a bound, so the actions may be ranked by increasing
logging probability. -/
def HeterogeneousUpper : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
    ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ] (q : Fin d → ℝ),
    IsProbVec q →
    ∃ T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ, IsMarkovKernel T ∧
      (∀ D, T D = Measure.dirac (menuEstimate μ q D)) ∧
      ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
        squaredError (logLaw μ id κ n) T (menuValue q κ) ≤
          ENNReal.ofReal (36 * (∑ x, q x * rowUpper μ n x) ^ 2)

/-- Use the midpoint of the outcome range if a row's sampling bound exceeds one half. -/
def midpointRowEstimate (μ : Measure (Σ x, Fin (k x))) (x : Fin d)
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  if 6 * rowUpper μ n x ≤ 1 / 2 then menuRowEstimate μ x D else 1 / 2

/-- The target-weighted average of the row estimates with a midpoint fallback. -/
def midpointMenuEstimate (μ : Measure (Σ x, Fin (k x))) (q : Fin d → ℝ)
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  ∑ x, q x * midpointRowEstimate μ x D

/-- A deterministic method incurs root mean squared error at most the
target-weighted sum of the row radii capped at one half after scaling.
An unsupported row contributes precisely half its target mass to the bound. -/
def MidpointMenuUpper : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
    ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ] (q : Fin d → ℝ),
    IsProbVec q →
    ∃ T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ, IsMarkovKernel T ∧
      (∀ D, T D = Measure.dirac (midpointMenuEstimate μ q D)) ∧
      ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
        squaredError (logLaw μ id κ n) T (menuValue q κ) ≤
          ENNReal.ofReal ((∑ x, q x * min (1 / 2) (6 * rowUpper μ n x)) ^ 2)

/-- Target mass of contexts containing any action with zero logging probability. -/
def missingMenuMass (μ : Measure (Σ x, Fin (k x))) (q : Fin d → ℝ) : ℝ := by
  classical
  exact ∑ x, q x * if ∃ a : Fin (k x), μ.real {⟨x, a⟩} = 0 then 1 else 0

open Filter Topology

/-- For fixed menus and design, the root risk bound tends to half the target
mass of contexts with a missing action. Its squared form is in the units
of the risk for a randomized estimator. -/
def MidpointMenuLimit : Prop :=
  ∀ {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) (q : Fin d → ℝ),
    let B := fun n : ℕ => ∑ x, q x * min (1 / 2) (6 * rowUpper μ n x)
    Tendsto B atTop (𝓝 (missingMenuMass μ q / 2)) ∧
      Tendsto (fun n => ENNReal.ofReal (B n ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((missingMenuMass μ q / 2) ^ 2)))

end BestPolicyValue.Causal.LogValue
