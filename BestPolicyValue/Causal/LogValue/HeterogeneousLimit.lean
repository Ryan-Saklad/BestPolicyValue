module

public import BestPolicyValue.Causal.LogValue.HeterogeneousRow

@[expose] public section

/-! # The limiting upper bound with unobserved menu actions

With the design fixed, the radius tends to zero in every fully observed
row. A row with even one missing action always uses the midpoint bound.
Both claims hold without sorting the actions. The bounded-response
principle goes back to Manski, *Nonparametric Bounds on Treatment
Effects* (1990). For fixed-policy evaluation with unsupported actions,
see Khan, Saveski and Ugander (arXiv:2305.11812, §3.1, (9)--(10)).
For an optimized policy the worst case can hide the best action in
any row with incomplete support.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))

theorem cellNoise_tendsto_zero {p : ℝ} (hp : 0 < p) (z : ℝ) :
    Tendsto (fun n => cellNoise n p z) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => z / (n * p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  simp only [cellNoise, ite_eq_left hp]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min ht.sqrt

variable [∀ x, NeZero (k x)]

theorem rowUpper_tendsto_zero (x : Fin d) (h : ∀ a : Fin (k x), 0 < μ.real {⟨x, a⟩}) :
    Tendsto (fun n => rowUpper μ n x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn using ha.trans (rowUpper_pos μ hn x)
  · have bound (a : Fin (k x)) :
        ∀ᶠ n in atTop, cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)) < b :=
      (cellNoise_tendsto_zero (h a) _).eventually (gt_mem_nhds hb)
    filter_upwards [eventually_all.mpr bound] with n hn
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a : Fin (k x) =>
      cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)))
    rw [rowUpper, ← ha]
    exact hn a

omit [∀ x, NeZero (k x)] in
/-- An unsupported row contributes exactly one half for every sample size. -/
theorem midpointRadius_missing (n : ℕ) (x : Fin d)
    (h : ∃ a : Fin (k x), μ.real {⟨x, a⟩} = 0) :
    min (1 / 2) (6 * rowUpper μ n x) = 1 / 2 := by
  obtain ⟨a, ha⟩ := h
  have hb : cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)) ≤ rowUpper μ n x :=
    le_ciSup (Set.finite_range (fun i : Fin (k x) =>
      cellNoise n (μ.real {⟨x, i⟩}) (1 + Real.log ((i.val : ℝ) + 1)))).bddAbove a
  simp [ha, cellNoise] at hb
  exact min_eq_left (by linarith only [hb])

theorem midpointBound_tendsto (q : Fin d → ℝ) :
    Tendsto (fun n => ∑ x, q x * min (1 / 2) (6 * rowUpper μ n x)) atTop
      (𝓝 (missingMenuMass μ q / 2)) := by
  classical
  rw [missingMenuMass, Finset.sum_div]
  refine tendsto_finsetSum _ fun x _ => ?_
  by_cases h : ∃ a : Fin (k x), μ.real {⟨x, a⟩} = 0
  · simp only [midpointRadius_missing μ _ x h, ite_eq_left h, mul_one, mul_one_div]
    exact tendsto_const_nhds
  · have hpos (a : Fin (k x)) : 0 < μ.real {⟨x, a⟩} :=
      lt_of_le_of_ne measureReal_nonneg (fun he => h ⟨a, he.symm⟩)
    have ht := (tendsto_const_nhds (x := (1 : ℝ) / 2)).min
      ((rowUpper_tendsto_zero μ x hpos).const_mul 6)
    simpa [h] using ht.const_mul (q x)

/-- The certified squared risk tends to one quarter of the squared
target mass of rows with a missing action. -/
theorem midpointMenuLimit : MidpointMenuLimit := by
  intro d k hk μ q
  exact ⟨midpointBound_tendsto μ q, ENNReal.tendsto_ofReal ((midpointBound_tendsto μ q).pow 2)⟩

end BestPolicyValue.Causal.LogValue
