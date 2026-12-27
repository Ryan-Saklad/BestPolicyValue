module

public import BestPolicyValue.Causal.LogValue.ManyPlansStatement
public import BestPolicyValue.Foundations.Probability.Vector

@[expose] public section

/-! # Policy value under distinct logging and target populations

The menu size k x, probability of each logged pair, and target frequency of each context
are arbitrary. The two row bounds use ranks of actions by increasing logging probability.
A wholly unobserved action incurs unit uncertainty even in a menu of size one.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

variable {d : ℕ} {k : Fin d → ℕ}

/-- The finite dependent set of context--action pairs is discrete. -/
instance menuCellsDiscrete : DiscreteMeasurableSpace (Σ x, Fin (k x)) where
  forall_measurableSet _ := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro x
    exact MeasurableSpace.map_def.mpr (by exact MeasurableSet.of_discrete)

/-- The best policy may choose a separate action in every context, with averaging
under the target population q. -/
def menuValue (q : Fin d → ℝ) (κ : Kernel (Σ x, Fin (k x)) I) : ℝ :=
  ∑ x, q x * ⨆ a : Fin (k x), ∫ y, (y : ℝ) ∂κ ⟨x, a⟩

/-- A truncated sampling error for a cell of probability p, with logarithmic factor z. -/
def cellNoise (n : ℕ) (p z : ℝ) : ℝ :=
  if 0 < p then min 1 (Real.sqrt (z / (n * p))) else 1

/-- The upper estimate uses the logging probabilities, with one extra log-rank
factor to control all actions in the same context. -/
def rowUpper (μ : Measure (Σ x, Fin (k x))) (n : ℕ) (x : Fin d) : ℝ :=
  ⨆ a : Fin (k x), cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1))

/-- Increasing logging probability within each row. Ties are allowed. -/
def MenuSorted (μ : Measure (Σ x, Fin (k x))) : Prop :=
  ∀ x : Fin d, Monotone (fun a : Fin (k x) => μ.real {⟨x, a⟩})

/-- Lower estimate from the first j actions in increasing order of logging probability.
A zero-probability action gives unit uncertainty independently of its rank. -/
def prefixLower (n L j : ℕ) (p : ℝ) : ℝ :=
  if 0 < p then
    if 800 * L ^ 2 ≤ j then
      cellNoise n p (Real.log (1 + j / (1280000 * (L : ℝ) ^ 3)))
    else 0
  else 1

/-- The strongest lower estimate over all prefixes of a context's sorted menu. -/
def rowLower (μ : Measure (Σ x, Fin (k x))) (n L : ℕ) (x : Fin d) : ℝ :=
  ⨆ a : Fin (k x), prefixLower n L (a.val + 1) (μ.real {⟨x, a⟩})

end BestPolicyValue.Causal.LogValue
