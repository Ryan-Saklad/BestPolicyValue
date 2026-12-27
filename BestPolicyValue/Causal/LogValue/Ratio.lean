module

public import BestPolicyValue.Causal.LogValue.LeastErrorStatement
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # The ratio of two laws, and how much can happen that the log hardly shows

* `IsRatio.setIntegral`: means under the plan, away from `L = ∞`, are means of `L` times the
  function in the data.
* `exists_isRatio`: every two finite measures have a ratio.
* `isRatio_singleton`: for countably many values it is the quotient of the two probabilities.
* `existsUnique_scale`: for `s > 0` there is exactly one `e > 0` with `e² = s E* min(L, e / s)`.
* `scale_le_reachG`: this number is at most `G(s)`.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {L : Ω → ℝ≥0∞}

theorem unit_mul_le {a b : ℝ} (ha : a ≤ 1) (b0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha b0).trans (by linarith)

/-! ### A number of `[0, ∞]` cut at `x` -/

/-- The number `min(a, x)`, as a real number. -/
def cut (a : ℝ≥0∞) (x : ℝ) : ℝ := (min a (ENNReal.ofReal x)).toReal

theorem cut_nonneg (a : ℝ≥0∞) (x : ℝ) : 0 ≤ cut a x := ENNReal.toReal_nonneg

theorem cut_top {x : ℝ} (hx : 0 ≤ x) : cut ∞ x = x := by simp [cut, hx]

theorem cut_eq {a : ℝ≥0∞} (ha : a ≠ ∞) {x : ℝ} (hx : 0 ≤ x) : cut a x = min a.toReal x := by
  rw [cut, ENNReal.toReal_min ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

theorem cut_le (a : ℝ≥0∞) {x : ℝ} (hx : 0 ≤ x) : cut a x ≤ x := by
  by_cases ha : a = ∞
  · rw [ha, cut_top hx]
  · rw [cut_eq ha hx]; exact min_le_right _ _

theorem cut_mono (a : ℝ≥0∞) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cut a x ≤ cut a y := by
  by_cases ha : a = ∞
  · rwa [ha, cut_top hx, cut_top (hx.trans hxy)]
  · rw [cut_eq ha hx, cut_eq ha (hx.trans hxy)]; exact min_le_min_left _ hxy

theorem cut_sub_le (a : ℝ≥0∞) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cut a y - cut a x ≤ y - x := by
  by_cases ha : a = ∞
  · rw [ha, cut_top hx, cut_top (hx.trans hxy)]
  · rw [cut_eq ha hx, cut_eq ha (hx.trans hxy)]
    rcases le_total a.toReal x with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hxy)]; linarith
    · rw [min_eq_right h]; linarith [min_le_right a.toReal y]

/-- The quotient `min(a, x) / x` does not grow with `x`. -/
theorem mul_cut_le (a : ℝ≥0∞) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * cut a y ≤ y * cut a x := by
  by_cases ha : a = ∞
  · rw [ha, cut_top hx, cut_top (hx.trans hxy), mul_comm]
  · have h0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    rw [cut_eq ha hx, cut_eq ha (hx.trans hxy)]
    rcases le_total a.toReal x with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hxy)]; exact mul_le_mul_of_nonneg_right hxy h0
    · rw [min_eq_right h, mul_comm y]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hx

theorem measurable_cut (hL : Measurable L) (x : ℝ) : Measurable fun v => cut (L v) x :=
  (hL.min measurable_const).ennreal_toReal

theorem integrable_of_mem_Icc {ρ : Measure Ω} [IsFiniteMeasure ρ] {f : Ω → ℝ} (hf : Measurable f)
    {a b : ℝ} (h : ∀ v, f v ∈ Icc a b) : Integrable f ρ :=
  Integrable.of_mem_Icc a b hf.aemeasurable (.of_forall h)

theorem integrable_cut [IsFiniteMeasure ν] (hL : Measurable L) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun v => cut (L v) x) ν :=
  integrable_of_mem_Icc (measurable_cut hL x) fun _ => ⟨cut_nonneg _ _, cut_le _ hx⟩

theorem cutMean_eq (ν : Measure Ω) (L : Ω → ℝ≥0∞) (x : ℝ) : cutMean ν L x = ∫ v, cut (L v) x ∂ν :=
  rfl

theorem cutMean_nonneg (ν : Measure Ω) (L : Ω → ℝ≥0∞) (x : ℝ) : 0 ≤ cutMean ν L x :=
  integral_nonneg fun _ => cut_nonneg _ _

/-! ### Means under the plan as means in the data -/

theorem IsRatio.measurableSet_top (h : IsRatio μ ν L) : MeasurableSet {v | L v ≠ ∞} :=
  (h.measurable (measurableSet_singleton ∞)).compl

theorem IsRatio.lt_top (h : IsRatio μ ν L) : ∀ᵐ v ∂μ, L v < ∞ :=
  h.finite.mono fun _ hv => lt_top_iff_ne_top.2 hv

/-- Away from `L = ∞`, the mean of `f` under the plan is the mean of `L f` in the data. -/
theorem IsRatio.setIntegral (h : IsRatio μ ν L) (f : Ω → ℝ) :
    ∫ v in {v | L v ≠ ∞}, f v ∂ν = ∫ v, (L v).toReal * f v ∂μ := by
  rw [h.density, integral_withDensity_eq_integral_toReal_smul h.measurable h.lt_top]
  rfl

theorem IsRatio.setLIntegral (h : IsRatio μ ν L) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in {v | L v ≠ ∞}, f v ∂ν = ∫⁻ v, L v * f v ∂μ := by
  rw [h.density, lintegral_withDensity_eq_lintegral_mul _ h.measurable hf]
  rfl

theorem IsRatio.integrable (h : IsRatio μ ν L) {f : Ω → ℝ} (hf : Integrable f ν) :
    Integrable (fun v => (L v).toReal * f v) μ := by
  have := hf.restrict (s := {v | L v ≠ ∞})
  rw [h.density, integrable_withDensity_iff_integrable_smul' h.measurable h.lt_top] at this
  exact this

/-- If `f` vanishes where `L = ∞`, the mean of `f` under the plan is the mean of `L f` in the
data. -/
theorem IsRatio.integral (h : IsRatio μ ν L) {f : Ω → ℝ} (hf : ∀ v, L v = ∞ → f v = 0) :
    ∫ v, f v ∂ν = ∫ v, (L v).toReal * f v ∂μ := by
  rw [← h.setIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro v hv
  exact hf v (by simpa using hv)

/-- The mean of `L f` in the data is at most the mean of `f ≥ 0` under the plan. -/
theorem IsRatio.integral_mul_le (h : IsRatio μ ν L) {f : Ω → ℝ} (hf : Integrable f ν)
    (h0 : ∀ v, 0 ≤ f v) : ∫ v, (L v).toReal * f v ∂μ ≤ ∫ v, f v ∂ν := by
  rw [← h.setIntegral]
  exact setIntegral_le_integral hf (.of_forall h0)

/-- **Existence.** Every two finite measures have a ratio. -/
theorem exists_isRatio (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ L : Ω → ℝ≥0∞, IsRatio μ ν L := by
  classical
  obtain ⟨S, hS, hs, hμ⟩ := ν.mutuallySingular_singularPart μ
  set D := ν.rnDeriv μ with hD
  have hDm : Measurable D := Measure.measurable_rnDeriv ν μ
  set S' : Set Ω := S ∩ {v | D v ≠ ∞} with hS'
  have hS'm : MeasurableSet S' := hS.inter (hDm (measurableSet_singleton ∞)).compl
  have hμS' : ∀ᵐ v ∂μ, v ∈ S' := by
    have h1 : ∀ᵐ v ∂μ, v ∈ S := by
      rw [ae_iff]; simpa [Set.compl_def] using hμ
    filter_upwards [h1, Measure.rnDeriv_lt_top ν μ] with v h1 h2 using ⟨h1, h2.ne⟩
  refine ⟨fun v => if v ∈ S' then D v else ∞, Measurable.ite hS'm hDm measurable_const, ?_, ?_⟩
  · filter_upwards [hμS'] with v hv
    rw [ite_eq_left hv]
    exact hv.2
  · have hset : {v | (if v ∈ S' then D v else ∞) ≠ ∞} = S' := by
      ext v
      by_cases hv : v ∈ S'
      · simp only [Set.mem_ofPred_eq, hv, ite_true, iff_true]
        exact hv.2
      · simp [hv]
    rw [hset]
    conv_lhs => rw [ν.haveLebesgueDecomposition_add μ]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.2 (measure_mono_null inter_subset_left hs),
      zero_add, Measure.restrict_eq_self_of_ae_mem
        ((withDensity_absolutelyContinuous μ _).ae_le hμS')]
    refine withDensity_congr_ae ?_
    filter_upwards [hμS'] with v hv
    rw [ite_eq_left hv]

/-- If `V` has countably many values, the ratio is the quotient of the two probabilities. It is `∞`
exactly at the values that occur only under the plan. -/
theorem isRatio_singleton [Countable Ω] [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : IsRatio μ ν fun v => ν {v} / μ {v} := by
  have top (v : Ω) : ν {v} / μ {v} ≠ ∞ ↔ μ {v} = 0 → ν {v} = 0 := by
    rw [Ne, ENNReal.div_eq_top]
    simp only [measure_ne_top, false_and, or_false, not_and]
    tauto
  refine ⟨.of_discrete, ?_, ?_⟩
  · rw [ae_iff]
    refine (measure_null_iff_singleton (Set.to_countable _)).2 fun v hv => ?_
    by_contra h0
    exact hv ((top v).2 fun h => absurd h h0)
  · refine Measure.ext_of_singleton fun v => ?_
    rw [withDensity_apply _ (measurableSet_singleton v), Measure.restrict_apply
      (measurableSet_singleton v), lintegral_singleton]
    by_cases hv : ν {v} / μ {v} ≠ ∞
    · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hv)]
      by_cases h0 : μ {v} = 0
      · rw [h0, mul_zero, (top v).1 hv h0]
      · rw [ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
    · have h0 : μ {v} = 0 := by
        by_contra h0
        exact hv ((top v).2 fun h => absurd h h0)
      rw [h0, mul_zero, Set.singleton_inter_eq_empty.2 hv, measure_empty]

/-! ### The cut mean -/

section CutMean

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cutMean_le (hL : Measurable L) {x : ℝ} (hx : 0 ≤ x) : cutMean ν L x ≤ x := by
  have := integral_mono (integrable_cut (ν := ν) hL hx) (integrable_const x)
    fun v => cut_le (L v) hx
  rw [cutMean_eq]
  simpa using this

theorem cutMean_mono (hL : Measurable L) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cutMean ν L x ≤ cutMean ν L y :=
  integral_mono (integrable_cut hL hx) (integrable_cut hL (hx.trans hxy))
    fun v => cut_mono (L v) hx hxy

theorem cutMean_sub_le (hL : Measurable L) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cutMean ν L y - cutMean ν L x ≤ y - x := by
  have hy := hx.trans hxy
  rw [cutMean_eq, cutMean_eq, ← integral_sub (integrable_cut hL hy) (integrable_cut hL hx)]
  have := integral_mono (((integrable_cut (ν := ν) hL hy).sub (integrable_cut hL hx)))
    (integrable_const (y - x)) fun v => cut_sub_le (L v) hx hxy
  simpa using this

/-- The quotient `E* min(L, x) / x` does not grow with `x`. -/
theorem mul_cutMean_le (hL : Measurable L) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * cutMean ν L y ≤ y * cutMean ν L x := by
  rw [cutMean_eq, cutMean_eq, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((integrable_cut hL (hx.trans hxy)).const_mul _)
    ((integrable_cut hL hx).const_mul _) fun v => mul_cut_le (L v) hx hxy

theorem continuousOn_cutMean (hL : Measurable L) : ContinuousOn (cutMean ν L) (Ici 0) := by
  have : LipschitzOnWith 1 (cutMean ν L) (Ici 0) := by
    refine LipschitzOnWith.of_le_add_mul 1 fun x hx y hy => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h | h
    · linarith [cutMean_mono (ν := ν) hL hx h, abs_nonneg (x - y)]
    · linarith [cutMean_sub_le (ν := ν) hL hy h, le_abs_self (x - y)]
  exact this.continuousOn

/-- The plan rarely meets values with a small ratio: `E* min(L, x) ≥ x (1 - x)`. -/
theorem mul_one_sub_le_cutMean (h : IsRatio μ ν L) {x : ℝ} (hx : 0 < x) :
    x * (1 - x) ≤ cutMean ν L x := by
  classical
  -- the function `1 - cut / x` is at most the indicator of `L < x`
  set f : Ω → ℝ := fun v => 1 - cut (L v) x / x with hf
  have f0 (v) : 0 ≤ f v := by
    have := div_le_one_of_le₀ (cut_le (L v) hx.le) hx.le
    simp only [hf]; linarith
  have f1 (v) : f v ≤ 1 := by
    have := div_nonneg (cut_nonneg (L v) x) hx.le
    simp only [hf]; linarith
  have fm : Measurable f := measurable_const.sub ((measurable_cut h.measurable x).div_const x)
  have fi : Integrable f ν := integrable_of_mem_Icc fm fun v => ⟨f0 v, f1 v⟩
  have key : ∫ v, f v ∂ν ≤ x := by
    rw [h.integral (f := f) fun v hv => by simp [hf, hv, cut_top hx.le, hx.ne']]
    have := integral_mono (h.integrable fi) (integrable_const x) fun v => ?_
    · simpa using this
    · change (L v).toReal * f v ≤ x
      by_cases hv : L v = ∞
      · simp [hv, hx.le]
      · simp only [hf]
        rw [cut_eq hv hx.le]
        have h0 : 0 ≤ (L v).toReal := ENNReal.toReal_nonneg
        rcases le_total (L v).toReal x with h1 | h1
        · rw [min_eq_left h1]
          have : 0 ≤ (L v).toReal / x := div_nonneg h0 hx.le
          nlinarith
        · rw [min_eq_right h1, div_self hx.ne']; simp [hx.le]
  have eq : ∫ v, f v ∂ν = 1 - cutMean ν L x / x := by
    simp only [hf]
    rw [integral_sub (integrable_const _) ((integrable_cut h.measurable hx.le).div_const x),
      integral_div, cutMean_eq]
    simp
  rw [eq] at key
  have : cutMean ν L x / x * x = cutMean ν L x := div_mul_cancel₀ _ hx.ne'
  nlinarith

/-- **The number `e(s)`.** For `s > 0` there is exactly one `e > 0` with
`e² = s E* min(L, e / s)`. -/
theorem existsUnique_scale (h : IsRatio μ ν L) {s : ℝ} (hs : 0 < s) :
    ∃! e : ℝ, 0 < e ∧ e ^ 2 = s * cutMean ν L (e / s) := by
  -- in terms of `t = e / s` the equation is `s t² = E* min(L, t)`
  set K := cutMean ν L with hK
  set a : ℝ := 1 / (2 * (1 + s)) with ha
  have a0 : 0 < a := by positivity
  have a2 : a ≤ 1 / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have as : s * a < 1 / 2 := by
    rw [ha, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have a1 : a ≤ 1 / s := by
    rw [le_div_iff₀ hs]; linarith
  have cont : ContinuousOn (fun t => s * t ^ 2 - K t) (Icc a (1 / s)) :=
    (by fun_prop : Continuous fun t : ℝ => s * t ^ 2).continuousOn.sub
      ((continuousOn_cutMean h.measurable).mono fun t ht => a0.le.trans ht.1)
  have lo : s * a ^ 2 - K a ≤ 0 := by
    have := mul_one_sub_le_cutMean h a0
    nlinarith
  have hi : 0 ≤ s * (1 / s) ^ 2 - K (1 / s) := by
    have := cutMean_le (ν := ν) h.measurable (one_div_pos.2 hs).le
    have e : s * (1 / s) ^ 2 = 1 / s := by field_simp
    rw [e]; linarith
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc a1 cont ⟨lo, hi⟩
  have t0 : 0 < t := a0.trans_le ht.1
  have heq : s * t ^ 2 = K t := by simpa [sub_eq_zero] using ht0
  refine ⟨s * t, ⟨by positivity, ?_⟩, ?_⟩
  · rw [mul_div_cancel_left₀ _ hs.ne', ← heq]; ring
  · rintro e ⟨e0, he⟩
    set r := e / s with hr
    have r0 : 0 < r := by positivity
    have er : e = s * r := by rw [hr]; field_simp
    have hr2 : s * r ^ 2 = K r := by
      have : s * (s * r ^ 2) = s * K r := by rw [← he, er]; ring
      exact mul_left_cancel₀ hs.ne' this
    have : r = t := by
      rcases lt_trichotomy r t with hlt | heq' | hgt
      · have := mul_cutMean_le (ν := ν) h.measurable r0.le hlt.le
        rw [← hK, ← heq, ← hr2] at this
        have : s * (r * t) * t ≤ s * (r * t) * r := by nlinarith
        exact absurd (le_of_mul_le_mul_left this (by positivity)) (not_le.2 hlt)
      · exact heq'
      · have := mul_cutMean_le (ν := ν) h.measurable t0.le hgt.le
        rw [← hK, ← heq, ← hr2] at this
        have : s * (r * t) * r ≤ s * (r * t) * t := by nlinarith
        exact absurd (le_of_mul_le_mul_left this (by positivity)) (not_le.2 hgt)
    rw [er, this]

/-! ### The number `G(s)` -/

theorem reachG_bddAbove (μ ν : Measure Ω) [IsProbabilityMeasure ν] (s : ℝ) :
    BddAbove {x | ∃ u : Ω → ℝ, Measurable u ∧ (∀ v, u v ∈ Icc 0 1) ∧ ∫ v, u v ^ 2 ∂μ ≤ s ∧
      ∫ v, u v ∂ν = x} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, h01, -, rfl⟩
  have := integral_mono (integrable_of_mem_Icc (ρ := ν) hu h01) (integrable_const 1)
    fun v => (h01 v).2
  simpa using this

omit [IsProbabilityMeasure μ] in
/-- Every admissible function gives a lower bound for `G(s)`. -/
theorem le_reachG {s : ℝ} {u : Ω → ℝ} (hu : Measurable u) (h01 : ∀ v, u v ∈ Icc 0 1)
    (h2 : ∫ v, u v ^ 2 ∂μ ≤ s) : ∫ v, u v ∂ν ≤ reachG μ ν s :=
  le_csSup (reachG_bddAbove μ ν s) ⟨u, hu, h01, h2, rfl⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- An upper bound for all admissible functions bounds `G(s)`. -/
theorem reachG_le {s : ℝ} (hs : 0 ≤ s) {b : ℝ} (h : ∀ u : Ω → ℝ, Measurable u →
    (∀ v, u v ∈ Icc 0 1) → ∫ v, u v ^ 2 ∂μ ≤ s → ∫ v, u v ∂ν ≤ b) : reachG μ ν s ≤ b := by
  refine csSup_le ⟨0, fun _ => 0, measurable_const, fun _ => by simp, by simpa using hs, by simp⟩ ?_
  rintro _ ⟨u, hu, h01, h2, rfl⟩
  exact h u hu h01 h2

omit [IsProbabilityMeasure μ] in
theorem reachG_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ reachG μ ν s := by
  have := le_reachG (μ := μ) (ν := ν) (s := s) (u := fun _ => 0) measurable_const
    (fun _ => by simp) (by simpa using hs)
  simpa using this

omit [IsProbabilityMeasure μ] in
theorem reachG_le_one {s : ℝ} (hs : 0 ≤ s) : reachG μ ν s ≤ 1 := by
  refine reachG_le hs fun u hu h01 _ => ?_
  have := integral_mono (integrable_of_mem_Icc (ρ := ν) hu h01) (integrable_const 1)
    fun v => (h01 v).2
  simpa using this

/-- **The number `e(s)` is at most `G(s)`.** The function `min(1, s L / e)` is admissible. -/
theorem scale_le_reachG (h : IsRatio μ ν L) {s e : ℝ} (hs : 0 < s) (e0 : 0 < e)
    (he : e ^ 2 = s * cutMean ν L (e / s)) : e ≤ reachG μ ν s := by
  set t := e / s with ht
  have t0 : 0 < t := by positivity
  set u : Ω → ℝ := fun v => cut (L v) t / t with hu
  have um : Measurable u := (measurable_cut h.measurable t).div_const t
  have u01 (v) : u v ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (cut_nonneg _ _) t0.le, div_le_one_of_le₀ (cut_le _ t0.le) t0.le⟩
  have ui : Integrable u ν := integrable_of_mem_Icc um u01
  have eu : ∫ v, u v ∂ν = e := by
    simp only [hu]
    rw [integral_div, ← cutMean_eq, div_eq_iff t0.ne', ht, mul_div_assoc', eq_div_iff hs.ne', ← ht]
    linarith
  have key : ∫ v, u v ^ 2 ∂μ ≤ s := by
    have le : ∫ v, u v ^ 2 ∂μ ≤ ∫ v, (L v).toReal * u v / t ∂μ := by
      refine integral_mono_ae ?_ ((h.integrable ui).div_const t) ?_
      · exact integrable_of_mem_Icc (um.pow_const 2) fun v =>
          ⟨sq_nonneg _, pow_le_one₀ (u01 v).1 (u01 v).2⟩
      · filter_upwards [h.finite] with v hv
        change u v ^ 2 ≤ (L v).toReal * u v / t
        rw [mul_div_right_comm, sq]
        refine mul_le_mul_of_nonneg_right ?_ (u01 v).1
        simp only [hu]
        rw [cut_eq hv t0.le]
        exact div_le_div_of_nonneg_right (min_le_left _ _) t0.le
    have le2 := h.integral_mul_le ui fun v => (u01 v).1
    rw [integral_div] at le
    have : (∫ v, (L v).toReal * u v ∂μ) / t ≤ e / t := by
      rw [eu] at le2; exact div_le_div_of_nonneg_right le2 t0.le
    have hts : e / t = s := by rw [ht]; field_simp
    linarith
  rw [← eu]
  exact le_reachG um u01 key

end CutMean

end BestPolicyValue.Causal.LogValue
