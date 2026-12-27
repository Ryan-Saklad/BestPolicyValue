module

public import BestPolicyValue.Causal.LogValue.MenuRiskLimitStatement
public import BestPolicyValue.Causal.LogValue.HiddenMenuRisk
public import BestPolicyValue.Causal.LogValue.HeterogeneousUpper
public import BestPolicyValue.Causal.LogValue.HeterogeneousLimit

@[expose] public section

/-! # The exact limiting risk with missing actions

The missing-subset comparison of Li, Munos and Szepesvári (2015, Theorem 1)
and the midpoint estimate give matching bounds in the limit. In a row with
an unobserved action, a reward of one on that action can change the value of
the entire row. In a fully observed row the sampling radius vanishes.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Filter Topology
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

variable {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    (q : Fin d → ℝ) (hq : IsProbVec q)

omit [∀ x, NeZero (k x)] [IsProbabilityMeasure μ] in
/-- Taking E to consist of all structural zeros covers precisely the rows
contributing to the missing mass. -/
theorem missingMenuMass_eq_menuCoverage :
    missingMenuMass μ q = menuCoverage q {z | μ.real {z} = 0} := by
  classical
  simp [missingMenuMass, menuCoverage]

include hq in
/-- A structural zero yields an error floor for every sample size. -/
theorem missingMenuMass_le_menuRisk (n : ℕ) :
    ENNReal.ofReal ((missingMenuMass μ q / 2) ^ 2) ≤ menuRisk μ q n := by
  classical
  let E := {z | μ.real {z} = 0}
  have hE : μ.real E = 0 := by
    rw [measureReal_eq_zero_iff, measure_null_iff_singleton (Set.to_countable E)]
    exact fun z hz => (measureReal_eq_zero_iff (measure_ne_top μ {z})).mp hz
  have eq : menuCoverage q E = missingMenuMass μ q := (missingMenuMass_eq_menuCoverage μ q).symm
  have lower := menuRisk_hidden_floor μ q hq n E
  rw [eq, hE, sub_zero, one_pow, mul_one] at lower
  rw [show (missingMenuMass μ q / 2) ^ 2 = missingMenuMass μ q ^ 2 / 4 by ring]
  exact lower

include hq in
/-- Midpoint protection gives a finite upper bound in the same units. -/
theorem menuRisk_le_midpoint {n : ℕ} (hn : 0 < n) :
    menuRisk μ q n ≤ ENNReal.ofReal ((∑ x, q x * min (1 / 2) (6 * rowUpper μ n x)) ^ 2) := by
  obtain ⟨T, hT, _, upper⟩ := midpointMenuUpper hn μ q hq
  exact iInf₂_le_of_le T hT (iSup₂_le fun κ _ => upper κ)

include hq in
/-- The constant midpoint has squared loss at most one quarter, even at zero
sample size. -/
theorem menuRisk_le_quarter (n : ℕ) : menuRisk μ q n ≤ ENNReal.ofReal (1/4) := by
  let T : Kernel (Fin n → (Σ x, Fin (k x)) × I) ℝ :=
    Kernel.deterministic (fun _ => (1 : ℝ) / 2) measurable_const
  refine iInf₂_le_of_le T inferInstance (iSup₂_le fun κ hκ => ?_)
  have lo : 0 ≤ menuValue q κ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 x) (menuRowValue_mem κ x).1
  have hi : menuValue q κ ≤ 1 := by
    refine le_trans ?_ hq.2.le
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hq.1 x) (menuRowValue_mem κ x).2
  simp only [T, squaredError_deterministic, lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)])

/-- The midpoint bound is exact whenever an unobserved set meets every
positive-weight row with probability one, including the empty log. -/
theorem menuRiskQuarter : MenuRiskQuarter := by
  intro d k _ μ _ q hq n h
  refine le_antisymm (menuRisk_le_quarter μ q hq n) ?_
  rcases h with rfl | miss
  · have cover : menuCoverage q (Set.univ : Set (Σ x, Fin (k x))) = 1 := by
      simpa [menuCoverage] using hq.2
    have lower := menuRisk_hidden_floor μ q hq 0 Set.univ
    simpa only [cover, one_pow, pow_zero, mul_one] using lower
  · have lower := missingMenuMass_le_menuRisk μ q hq n
    rw [miss, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at lower
    exact lower

/-- The finite bounds meet at one quarter of the squared mass of rows with
missing actions. The order of optimization is infimum over the randomized
method followed by supremum over the response law. -/
theorem menuRiskLimit : MenuRiskLimit := by
  intro d k _ μ _ q hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (midpointMenuLimit μ q).2 (.of_forall (missingMenuMass_le_menuRisk μ q hq)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using menuRisk_le_midpoint μ q hq hn

end BestPolicyValue.Causal.LogValue
