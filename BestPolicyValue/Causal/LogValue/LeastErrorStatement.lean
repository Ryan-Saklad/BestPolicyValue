module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public section

/-! # The log, the plan and the least error

A context `V` is all that comes before an outcome `Y` between `0` and `1`. In the data `V` has the
law `μ`, under the plan it has the law `ν`. Both laws are fixed. The rule that draws `Y` from `V` is
the same in the data and under the plan, and nothing is known about it.

* `IsRatio μ ν L`: `L` is the ratio of the probabilities of a value of `V` under the plan and in the
  data. It is `∞` for values that occur only under the plan.
* `planValue ν κ`: the mean of `Y` under the plan, if `κ` is the rule of `Y`.
* `logLaw μ obs κ m`: the law of `m` independent records. A record shows `obs V` and `Y`. If all of
  `V` is recorded, then `obs` is the identity.
* `minimaxError S`: the least error of a method. The set `S` lists all cases that can occur, each
  with the law of what is seen and the number that is wanted. A method may use a random draw of its
  own. Its error is the root of its mean squared error in the worst case.
* `leastError μ ν obs m`: the least error for the mean of `Y` under the plan from `m` records, in
  the worst case over all rules of `Y`.
* `reachF μ ν s` and `reachG μ ν s`: how much can happen under the plan that the log hardly shows.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]

/-- `L` is the ratio of the probability of a value under `ν` to its probability under `μ`. The set
`L = ∞` has probability `0` under `μ`, and outside of it `L` is the density of `ν` with respect to
`μ`. -/
structure IsRatio (μ ν : Measure Ω) (L : Ω → ℝ≥0∞) : Prop where
  measurable : Measurable L
  finite : ∀ᵐ v ∂μ, L v ≠ ∞
  density : ν.restrict {v | L v ≠ ∞} = μ.withDensity L

/-- The mean of the outcome under the plan. The context has the law `ν`, and the outcome is drawn
from it by the rule `κ`. -/
def planValue (ν : Measure Ω) (κ : Kernel Ω I) : ℝ := ∫ v, ∫ y, (y : ℝ) ∂κ v ∂ν

/-- The law of one record `(obs V, Y)`, if `V` has the law `μ` and `Y` is drawn by the rule `κ`. -/
def recordLaw (μ : Measure Ω) (obs : Ω → O) (κ : Kernel Ω I) : Measure (O × I) :=
  (μ ⊗ₘ κ).map (Prod.map obs id)

/-- The law of `m` independent records. -/
def logLaw (μ : Measure Ω) (obs : Ω → O) (κ : Kernel Ω I) (m : ℕ) : Measure (Fin m → O × I) :=
  Measure.pi fun _ => recordLaw μ obs κ

/-- The mean squared error of a method `T` for the number `θ`, if `P` is the law of what is seen.
A method that sees `x` answers with a random draw from `T x`. -/
def squaredError (P : Measure X) (T : Kernel X ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ t, ENNReal.ofReal ((t - θ) ^ 2) ∂T x ∂P

/-- The error of a method: the root of its mean squared error in the worst of the cases in `S`. A
case is a pair of the law of what is seen and the number that is wanted. -/
def worstError (S : Set (Measure X × ℝ)) (T : Kernel X ℝ) : ℝ≥0∞ :=
  ⨆ p ∈ S, squaredError p.1 T p.2 ^ (1 / 2 : ℝ)

/-- The least error of all methods for the cases in `S`. -/
def minimaxError (S : Set (Measure X × ℝ)) : ℝ≥0∞ :=
  ⨅ (T : Kernel X ℝ) (_ : IsMarkovKernel T), worstError S T

/-- The cases for `m` records of a log: one case for each rule of the outcome. -/
def logCases (μ ν : Measure Ω) (obs : Ω → O) (m : ℕ) : Set (Measure (Fin m → O × I) × ℝ) :=
  {p | ∃ κ : Kernel Ω I, IsMarkovKernel κ ∧ p = (logLaw μ obs κ m, planValue ν κ)}

/-- The least error for the mean of the outcome under the plan from `m` records of the log, in the
worst case over all rules of the outcome. -/
def leastError (μ ν : Measure Ω) (obs : Ω → O) (m : ℕ) : ℝ≥0∞ :=
  minimaxError (logCases μ ν obs m)

/-- The number `F(s)`: the largest mean under the plan of a function between `0` and `1` whose mean
in the data is at most `s`. -/
def reachF (μ ν : Measure Ω) (s : ℝ) : ℝ :=
  sSup {x | ∃ u : Ω → ℝ, Measurable u ∧ (∀ v, u v ∈ Set.Icc 0 1) ∧ ∫ v, u v ∂μ ≤ s ∧
    ∫ v, u v ∂ν = x}

/-- The number `G(s)`: the largest mean under the plan of a function between `0` and `1` whose
square has at most the mean `s` in the data. -/
def reachG (μ ν : Measure Ω) (s : ℝ) : ℝ :=
  sSup {x | ∃ u : Ω → ℝ, Measurable u ∧ (∀ v, u v ∈ Set.Icc 0 1) ∧ ∫ v, u v ^ 2 ∂μ ≤ s ∧
    ∫ v, u v ∂ν = x}

/-- The number `E* min(L, x)`: the mean under the plan of the ratio, cut at `x`. -/
def cutMean (ν : Measure Ω) (L : Ω → ℝ≥0∞) (x : ℝ) : ℝ :=
  ∫ v, (min (L v) (ENNReal.ofReal x)).toReal ∂ν

/-- The rule for which the outcome is a fair coin, whatever the context is. -/
def fairCoinRule : Kernel Ω I :=
  Kernel.const Ω ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)

end BestPolicyValue.Causal.LogValue
