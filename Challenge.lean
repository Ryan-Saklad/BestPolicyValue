module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.UnitInterval

/-! # Designing a log to estimate the value of the best policy

A fixed joint logging law `μ` over finite context–action pairs `(x, a)` generates `n` independent
records `((X_i, A_i), Y_i)` with arbitrary conditional outcome laws `κ` on `[0, 1]`. Given known
target context weights `q`, the target is the scalar optimal policy value
`V = ∑ x, q x * max_a E[Y | x, a]`. These ten statements formalize:
1. Policy-supremum identity for `menuValue` (Eq. (1)).
2. Minimax fixed-design bounds for the scalar-balance uniform-within-row rule (Theorem 1).
3. Row-level minimax design bounds in terms of context frequencies `m` (Eq. (6)).
4. Exact finite subset minimization, attainment, and equal-menu prefix scan (Theorem 3, Eq. (7)).
5. Uniqueness and `27/23` approximation ratio of the balance equation (Theorem 3, Eqs. (2), (8)).
6. Exact sharpness of the `27/23` factor on a nine-record two-context instance (Theorem 3).
7. Four-record two-context counterexample to prefix search for unequal menus (Example 4).
8. Minimax fixed-design risk sandwich in terms of optimal subset cost (Eq. (9)).
9. Fixed-log minimax risk bounds in sorted cell-mass ranks and wide-rank subsets (Theorem 5).
10. Hidden-set floor, fixed-design limiting risk, and exact `1/4` regime (Theorem 7). -/

@[expose] public section

noncomputable section

namespace BestPolicyValue.Main

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval Classical

/-! ## Finite probability vectors, menus, logs, and minimax risk -/

/-- Finite probability vector on `α`. -/
def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Optimal policy value: target-weighted sum of maximum conditional mean outcomes across rows. -/
def menuValue {d : ℕ} {k : Fin d → ℕ} (q : Fin d → ℝ)
    (κ : Kernel (Σ x, Fin (k x)) I) : ℝ :=
  ∑ x, q x * ⨆ a : Fin (k x), ∫ y, (y : ℝ) ∂κ ⟨x, a⟩

/-- Law of `n` independent records `((X_i, A_i), Y_i)` under logging law `μ` and response `κ`. -/
def logLaw {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))
    (κ : Kernel (Σ x, Fin (k x)) I) (n : ℕ) : Measure (Fin n → (Σ x, Fin (k x)) × I) :=
  Measure.pi fun _ => μ ⊗ₘ κ

/-- Extended nonnegative expected squared error of randomized estimator `T` for scalar `θ`. -/
def squaredError {X : Type*} [MeasurableSpace X] (P : Measure X)
    (T : Kernel X ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ t, ENNReal.ofReal ((t - θ) ^ 2) ∂T x ∂P

/-- Minimax squared risk over randomized estimators and bounded response kernels for fixed `μ`. -/
def menuRisk {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))
    (q : Fin d → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ, ⨅ _ : IsMarkovKernel T,
    ⨆ κ : Kernel (Σ x, Fin (k x)) I, ⨆ _ : IsMarkovKernel κ,
      squaredError (logLaw μ κ n) T (menuValue q κ)

/-- Optimal minimax squared risk over all fixed probability logging laws on context–action cells. -/
def optimalMenuRisk {d : ℕ} (k : Fin d → ℕ) (q : Fin d → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ μ : Measure (Σ x, Fin (k x)), ⨅ _ : IsProbabilityMeasure μ, menuRisk μ q n

/-! ## Sampling radii, scalar balance equation, and subset allocation -/

/-- Truncated cell sampling radius `min 1 (√(z / (n p)))`, equal to `1` at `p = 0`. -/
def cellNoise (n : ℕ) (p z : ℝ) : ℝ :=
  if 0 < p then min 1 (Real.sqrt (z / (n * p))) else 1

/-- Cube-root row load `(q² k (1 + log k))^(1/3)`. -/
def menuLoad (k : ℕ) (q : ℝ) : ℝ :=
  (q ^ 2 * k * (1 + Real.log k)) ^ ((3 : ℝ)⁻¹)

/-- Total clipped uncertainty profile `∑ x, min (q x) (t * menuLoad (k x) (q x))`. -/
def menuProfile {d : ℕ} (k : Fin d → ℕ) (q : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ x, min (q x) (t * menuLoad (k x) (q x))

/-- Scalar balance equation `t > 0` and `n t³ = ∑ x, min (q x) (t * menuLoad (k x) (q x))`. -/
def MenuBalance {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ (n : ℝ) * t ^ 3 = menuProfile k q t

/-- Balanced context logging mass `min (q x) (t * menuLoad (k x) (q x)) / (n t³)`. -/
def balancedMenuMass {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) (t : ℝ) (x : Fin d) : ℝ :=
  min (q x) (t * menuLoad (k x) (q x)) / (n * t ^ 3)

/-- Aggregate capped exposure `W(m)` when row `x` spreads context mass `m x` uniformly over `k x`. -/
def menuExposure {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (q m : Fin d → ℝ) : ℝ :=
  ∑ x, q x * cellNoise n (m x / k x) (1 + Real.log (k x))

/-- Marginal context logging distribution of a joint law `μ`. -/
def menuPopulation {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x))) (x : Fin d) : ℝ :=
  ∑ a : Fin (k x), μ.real {⟨x, a⟩}

/-- Subset allocation cost `∑_{x ∉ S} q_x + √((∑_{x ∈ S} ℓ_x)³ / n)`. -/
def menuSubsetCost {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) (S : Finset (Fin d)) : ℝ :=
  (∑ x ∈ Sᶜ, q x) + Real.sqrt ((∑ x ∈ S, menuLoad (k x) (q x)) ^ 3 / n)

/-- Load-proportional context allocation supported on `S`, falling back to `q` if total load is `0`. -/
def menuSubsetMass {d : ℕ} (k : Fin d → ℕ) (q : Fin d → ℝ) (S : Finset (Fin d)) (x : Fin d) : ℝ :=
  let U := ∑ i ∈ S, menuLoad (k i) (q i)
  if U = 0 then q x else if x ∈ S then menuLoad (k x) (q x) / U else 0

/-- Optimal finite subset cost `D = min_{S ⊆ [d]} menuSubsetCost n k q S`. -/
def menuDesignCost {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) : ℝ :=
  ⨅ S : Finset (Fin d), menuSubsetCost n k q S

/-! ## Rank-based row radii and missing-action coverage -/

/-- Increasing joint logging probabilities within every row. -/
def MenuSorted {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x))) : Prop :=
  ∀ x : Fin d, Monotone (fun a : Fin (k x) => μ.real {⟨x, a⟩})

/-- Upper rank-based row radius `r_x = max_j U(p_{xj}, 1 + log j)`. -/
def rowUpper {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x))) (n : ℕ) (x : Fin d) : ℝ :=
  ⨆ a : Fin (k x), cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1))

/-- Lower prefix term for rank `j` at testing level `L`. -/
def prefixLower (n L j : ℕ) (p : ℝ) : ℝ :=
  if 0 < p then
    if 800 * L ^ 2 ≤ j then
      cellNoise n p (Real.log (1 + j / (1280000 * (L : ℝ) ^ 3)))
    else 0
  else 1

/-- Lower rank-based row radius `s_x`. -/
def rowLower {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x))) (n L : ℕ) (x : Fin d) : ℝ :=
  ⨆ a : Fin (k x), prefixLower n L (a.val + 1) (μ.real {⟨x, a⟩})

/-- Qualifying row condition: a maximizing upper rank is unobserved or satisfies `j^(1-ρ) ≥ C L³`. -/
def WideMenu {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))
    (n L : ℕ) (ρ : ℝ) (x : Fin d) : Prop :=
  ∃ a : Fin (k x),
    rowUpper μ n x = cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)) ∧
    (μ.real {⟨x, a⟩} = 0 ∨ 1280000 * (L : ℝ) ^ 3 ≤ ((a.val : ℝ) + 1) ^ (1 - ρ))

/-- Target mass `q[E]` of rows containing at least one action in `E`. -/
def menuCoverage {d : ℕ} {k : Fin d → ℕ} (q : Fin d → ℝ) (E : Set (Σ x, Fin (k x))) : ℝ :=
  ∑ x, q x * (if ∃ a, (⟨x, a⟩ : Σ x, Fin (k x)) ∈ E then 1 else 0)

/-- Target mass `q[E₀]` of rows containing at least one cell with zero logging probability. -/
def missingMenuMass {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x))) (q : Fin d → ℝ) : ℝ :=
  ∑ x, q x * (if ∃ a : Fin (k x), μ.real {⟨x, a⟩} = 0 then 1 else 0)

/-! ## Principal theorems -/

/-- Policy value equals the maximum over deterministic contextual policies (Eq. (1)). -/
theorem menu_value_eq_policy_sup :
    ∀ {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)] (q : Fin d → ℝ), IsProbVec q →
      ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
        menuValue q κ =
          ⨆ π : (x : Fin d) → Fin (k x), ∑ x, q x * ∫ y, (y : ℝ) ∂κ ⟨x, π x⟩ := by
  sorry

/-- Choice of logging law (Theorem 1): the scalar balance equation has a unique positive root `t`;
sampling contexts via `balancedMenuMass` and actions uniformly admits a measurable deterministic
estimator achieving squared risk at most `36 (n t³)²`; and under the wide-menu condition,
`optimalMenuRisk ≥ ρ (23/27 · n t³)² / 400`. -/
theorem optimal_menu_design :
    ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ (q : Fin d → ℝ), IsProbVec q →
        (∃! t, MenuBalance n k q t) ∧
        ∀ t, MenuBalance n k q t →
          (∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧
            (∀ x (a : Fin (k x)), μ.real {⟨x, a⟩} = balancedMenuMass n k q t x / k x) ∧
            menuRisk μ q n ≤ ENNReal.ofReal (36 * (n * t ^ 3) ^ 2) ∧
            ∃ (f : (Fin n → (Σ x, Fin (k x)) × I) → ℝ) (hf : Measurable f),
              ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
                squaredError (logLaw μ κ n) (Kernel.deterministic f hf) (menuValue q κ) ≤
                  ENNReal.ofReal (36 * (n * t ^ 3) ^ 2)) ∧
          optimalMenuRisk k q n ≤ ENNReal.ofReal (36 * (n * t ^ 3) ^ 2) ∧
          ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
          ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
            (∀ x, 2560000 * (L x : ℝ) ^ 3 ≤ (k x : ℝ) ^ (1 - ρ)) →
            ENNReal.ofReal (ρ * (23 / 27 * (n * t ^ 3)) ^ 2 / 400) ≤ optimalMenuRisk k q n := by
  sorry

/-- Row-level design bounds (Eq. (6)): any context distribution `m` spread uniformly within rows
admits a measurable deterministic estimator achieving risk at most `36 W(m)²` for every target `q`,
while in wide menus every fixed design `μ` and randomized estimator `T` incurs binary-outcome risk
at least `ρ W(menuPopulation μ)² / 400`. -/
theorem row_design_bounds :
    (∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ m : Fin d → ℝ, IsProbVec m →
        ∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧ MenuSorted μ ∧
          (∀ (x : Fin d) (a : Fin (k x)), μ.real {⟨x, a⟩} = m x / k x) ∧
          ∀ q : Fin d → ℝ, IsProbVec q →
            ∃ (f : (Fin n → (Σ x, Fin (k x)) × I) → ℝ) (hf : Measurable f),
              ∀ (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ],
                squaredError (logLaw μ κ n) (Kernel.deterministic f hf) (menuValue q κ) ≤
                  ENNReal.ofReal (36 * menuExposure n k q m ^ 2)) ∧
    (∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ (q : Fin d → ℝ), IsProbVec q →
      ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        (∀ x, 2560000 * (L x : ℝ) ^ 3 ≤ (k x : ℝ) ^ (1 - ρ)) →
      ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
        (T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ) [IsMarkovKernel T],
        ∃ (κ : Kernel (Σ x, Fin (k x)) I), IsMarkovKernel κ ∧ (∀ v, κ v {0, 1} = 1) ∧
          ENNReal.ofReal (ρ * menuExposure n k q (menuPopulation μ) ^ 2 / 400) ≤
            squaredError (logLaw μ κ n) T (menuValue q κ)) := by
  sorry

/-- Exact finite subset characterization, attainment, and equal-menu prefix scan for `W(m)`
(Theorem 3, Eq. (7)). -/
theorem menu_subset_optimum :
    (∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ q : Fin d → ℝ, IsProbVec q →
        (⨅ m : {m : Fin d → ℝ // IsProbVec m}, menuExposure n k q m.1) =
          menuDesignCost n k q ∧
        ∃ S : Finset (Fin d), IsProbVec (menuSubsetMass k q S) ∧
          menuExposure n k q (menuSubsetMass k q S) = menuSubsetCost n k q S ∧
          (∀ R, menuSubsetCost n k q S ≤ menuSubsetCost n k q R) ∧
          ∀ m, IsProbVec m → menuExposure n k q (menuSubsetMass k q S) ≤ menuExposure n k q m) ∧
    (∀ {d n K : ℕ} [NeZero K], 0 < n →
      ∀ q : Fin d → ℝ, IsProbVec q → Antitone q →
        (⨅ m : {m : Fin d → ℝ // IsProbVec m}, menuExposure n (fun _ => K) q m.1) =
          ⨅ j : Fin (d + 1), menuSubsetCost n (fun _ => K) q
            (univ.filter (fun x : Fin d => x.val < j.val))) := by
  sorry

/-- Unique balance root and `27/23` approximation ratio for `W(m)` (Theorem 3, Eqs. (2), (8)). -/
theorem menu_allocation_bounds :
    ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ (q : Fin d → ℝ), IsProbVec q →
        (∃! t, MenuBalance n k q t) ∧
        ∀ t, MenuBalance n k q t →
          IsProbVec (balancedMenuMass n k q t) ∧
          menuExposure n k q (balancedMenuMass n k q t) ≤ n * t ^ 3 ∧
          ∀ m, IsProbVec m → 23 / 27 * (n * t ^ 3) ≤ menuExposure n k q m := by
  sorry

/-- Exact sharpness of the `27/23` exposure ratio on a nine-record two-context instance
(Theorem 3). -/
theorem menu_allocation_sharp :
    ∃ (k : Fin 2 → ℕ) (q m : Fin 2 → ℝ) (t : ℝ),
      (∀ x, 0 < k x) ∧ IsProbVec q ∧ IsProbVec m ∧ MenuBalance 9 k q t ∧
      IsProbVec (balancedMenuMass 9 k q t) ∧ 0 < menuExposure 9 k q m ∧
      menuExposure 9 k q (balancedMenuMass 9 k q t) = (27 / 23) * menuExposure 9 k q m ∧
      ∀ w, IsProbVec w → menuExposure 9 k q m ≤ menuExposure 9 k q w := by
  sorry

/-- Prefix search failure with unequal menus (Example 4): for `n = 4`, `k = (2, 1)`,
`q = (4/5, 1/5)`, both `q` and `q / A` strictly decrease, yet `{1}` is the unique optimal subset
of cost `9/10`. -/
theorem menu_prefix_failure :
    let k : Fin 2 → ℕ := fun i => if i = 0 then 2 else 1
    let q : Fin 2 → ℝ := fun i => if i = 0 then 4 / 5 else 1 / 5
    let A : Fin 2 → ℝ := fun i => (k i : ℝ) * (1 + Real.log (k i))
    IsProbVec q ∧ (∀ i, 0 < k i) ∧ (∀ i, A i < 4) ∧
      q 1 < q 0 ∧ q 1 / A 1 < q 0 / A 0 ∧
      menuSubsetCost 4 k q {1} = 9 / 10 ∧
      (∀ S : Finset (Fin 2), S ≠ {1} → 9 / 10 < menuSubsetCost 4 k q S) ∧
      1 < menuSubsetCost 4 k q univ := by
  sorry

/-- Minimax fixed-design risk sandwich in terms of the optimal subset cost `D` (Eq. (9)). -/
theorem menu_subset_risk :
    ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ (q : Fin d → ℝ), IsProbVec q →
        (∀ S : Finset (Fin d), ∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧
          (∀ x (a : Fin (k x)), μ.real {⟨x, a⟩} = menuSubsetMass k q S x / k x) ∧
          menuRisk μ q n ≤ ENNReal.ofReal (36 * menuSubsetCost n k q S ^ 2)) ∧
        optimalMenuRisk k q n ≤ ENNReal.ofReal (36 * menuDesignCost n k q ^ 2) ∧
        ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
        ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
          (∀ x, 2560000 * (L x : ℝ) ^ 3 ≤ (k x : ℝ) ^ (1 - ρ)) →
          ENNReal.ofReal (ρ * menuDesignCost n k q ^ 2 / 400) ≤ optimalMenuRisk k q n := by
  sorry

/-- Unequal logging probabilities (Theorem 5, Eqs. (12)–(13)): fixed-law minimax risk sandwich for
sorted logging probabilities, plus the `ρ / 200` lower bound over any qualifying `WideMenu` subset. -/
theorem menu_rank_risk :
    ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
      ∀ (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ], MenuSorted μ →
      ∀ (q : Fin d → ℝ), IsProbVec q →
      ∀ (L : Fin d → ℕ), (∀ x, 1 ≤ L x) → (∑ x, 1 / Real.exp (L x / 4)) ≤ 1 / 32 →
        ENNReal.ofReal ((∑ x, q x * rowLower μ n (L x) x) ^ 2 / 100) ≤ menuRisk μ q n ∧
        menuRisk μ q n ≤ ENNReal.ofReal ((∑ x, q x * min (1 / 2) (6 * rowUpper μ n x)) ^ 2) ∧
        ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        ∀ (S : Finset (Fin d)), (∀ x ∈ S, 0 < q x → WideMenu μ n (L x) ρ x) →
          ENNReal.ofReal (ρ * (∑ x ∈ S, q x * rowUpper μ n x) ^ 2 / 200) ≤ menuRisk μ q n := by
  sorry

/-- The cost of missing a set (Theorem 7): hidden-set lower floor for every `E`, limiting fixed-log
risk `q[E₀]² / 4` as `n → ∞`, and exact risk `1/4` whenever `n = 0` or `q[E₀] = 1`. -/
theorem missing_set_risk :
    ∀ {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
      (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ] (q : Fin d → ℝ), IsProbVec q →
      (∀ (n : ℕ) (E : Set (Σ x, Fin (k x))),
        ENNReal.ofReal (menuCoverage q E ^ 2 * (1 - μ.real E) ^ n / 4) ≤ menuRisk μ q n) ∧
      Tendsto (menuRisk μ q) atTop (𝓝 (ENNReal.ofReal ((missingMenuMass μ q / 2) ^ 2))) ∧
      (∀ n, n = 0 ∨ missingMenuMass μ q = 1 → menuRisk μ q n = ENNReal.ofReal (1 / 4)) := by
  sorry

end BestPolicyValue.Main
