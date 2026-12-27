module

public import BestPolicyValue.Causal.LogValue.PointMethods
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section

/-! # Logs with yes/no outcomes

`coinRule h` is the rule under which the outcome is a coin that shows `1` with probability
`(1 + h v) / 2` in the context `v`. All these rules are compared with the fair coin.

* `logLaw_coinRule`: the law of the log has the density `∏ᵢ (1 + h (vᵢ) (2 yᵢ - 1))` with respect to
  the log of a fair coin.
* `integral_coinLog_prod`: means of products over the records of a fair coin.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]

/-! ### Products of densities -/

/-- The mean of a product over independent draws is the product of the means. -/
theorem lintegral_pi_prod {m : ℕ} (P : Fin m → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    {f : Fin m → R → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi P = ∏ i, ∫⁻ r, f i r ∂P i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : Fin m → R) => f i (x i))
    (iIndepFun_pi (X := f) fun i => (hf i).aemeasurable)
    fun i => (hf i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval P i).lintegral_comp (hf i)

/-- The law of independent draws from laws with densities has the product of the densities. -/
theorem pi_withDensity {m : ℕ} (P : Fin m → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    {f : Fin m → R → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((P i).withDensity (f i))] :
    Measure.pi (fun i => (P i).withDensity (f i)) =
      (Measure.pi P).withDensity fun x => ∏ i, f i (x i) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have e : (pi univ s).indicator (fun x : Fin m → R => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    ext x
    by_cases hx : x ∈ pi univ s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [e, lintegral_pi_prod P fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-! ### Coins -/

/-- The outcome `y` as a sign: `1` for `y = 1` and `-1` for `y = 0`. -/
def side (y : I) : ℝ := 2 * (y : ℝ) - 1

theorem abs_side_le (y : I) : |side y| ≤ 1 := by
  unfold side; rw [abs_le]; constructor <;> linarith [y.2.1, y.2.2]

theorem side_sq_le (y : I) : side y ^ 2 ≤ 1 := by
  have := abs_side_le y
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this

@[simp] theorem side_zero : side 0 = -1 := by norm_num [side]

@[simp] theorem side_one : side 1 = 1 := by norm_num [side]

theorem measurable_side : Measurable side := (measurable_subtype_coe.const_mul 2).sub_const 1

theorem lintegral_fairCoin (f : I → ℝ≥0∞) (v : Ω) :
    ∫⁻ y, f y ∂fairCoinRule v = 1 / 2 * f 0 + 1 / 2 * f 1 := by
  simp [fairCoinRule]

theorem integral_fairCoin (f : I → ℝ) (v : Ω) :
    ∫ y, f y ∂fairCoinRule v = (f 0 + f 1) / 2 := by
  rw [fairCoinRule, Kernel.const_apply, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · simp; ring
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

instance : IsMarkovKernel (fairCoinRule : Kernel Ω I) := by
  refine ⟨fun v => ⟨?_⟩⟩
  have := lintegral_fairCoin (fun _ => 1) v
  simpa [ENNReal.inv_two_add_inv_two] using this

/-- The rule for which the outcome is `1` with probability `(1 + h v) / 2` and `0` otherwise. -/
def coinRule (h : Ω → ℝ) : Kernel Ω I :=
  Kernel.withDensity fairCoinRule fun v y => ENNReal.ofReal (1 + h v * side y)

theorem measurable_coinDensity {h : Ω → ℝ} (hh : Measurable h) :
    Measurable (Function.uncurry fun v y => ENNReal.ofReal (1 + h v * side y)) := by
  have h1 : Measurable fun p : Ω × I => h p.1 := hh.comp measurable_fst
  have h2 : Measurable fun p : Ω × I => side p.2 := measurable_side.comp measurable_snd
  exact (measurable_const.add (h1.mul h2)).ennreal_ofReal

theorem isMarkovKernel_coinRule {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) :
    IsMarkovKernel (coinRule h) := by
  refine ⟨fun v => ⟨?_⟩⟩
  rw [coinRule, Kernel.withDensity_apply _ (measurable_coinDensity hh), withDensity_apply _ .univ,
    Measure.restrict_univ, lintegral_fairCoin]
  have := abs_le.1 (h1 v)
  rw [side_zero, side_one, ← mul_add, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show 1 + h v * -1 + (1 + h v * 1) = 2 by ring, ENNReal.ofReal_ofNat, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_coinRule {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) (v : Ω) :
    ∫ y, (y : ℝ) ∂coinRule h v = (1 + h v) / 2 := by
  have hm : Measurable fun y : I => ENNReal.ofReal (1 + h v * side y) :=
    (measurable_const.add (measurable_side.const_mul _)).ennreal_ofReal
  have hv := abs_le.1 (h1 v)
  rw [coinRule, Kernel.withDensity_apply _ (measurable_coinDensity hh),
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_fairCoin]
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + h v)]

/-- The mean of the outcome under the plan, if the outcome is a coin. -/
theorem planValue_coinRule {ν : Measure Ω} [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : Measurable h)
    (h1 : ∀ v, |h v| ≤ 1) : planValue ν (coinRule h) = 1 / 2 + (∫ v, h v ∂ν) / 2 := by
  have hi : Integrable h ν :=
    integrable_of_mem_Icc (a := -1) (b := 1) hh fun v => abs_le.1 (h1 v)
  unfold planValue
  simp_rw [integral_coinRule hh h1]
  rw [integral_div, integral_add (integrable_const _) hi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem planValue_fairCoin {ν : Measure Ω} [IsProbabilityMeasure ν] :
    planValue ν (fairCoinRule : Kernel Ω I) = 1 / 2 := by
  unfold planValue
  simp_rw [integral_fairCoin]
  simp

/-! ### The log of a fair coin as reference -/

section Reference

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The law of `m` records with the whole context, if the outcome is a fair coin. -/
abbrev coinLog (m : ℕ) : Measure (Fin m → Ω × I) := logLaw μ id fairCoinRule m

/-- The density of the log of `coinRule h` with respect to the log of a fair coin. -/
def coinTilt (h : Ω → ℝ) {m : ℕ} (x : Fin m → Ω × I) : ℝ := ∏ i, (1 + h (x i).1 * side (x i).2)

variable {μ}

omit [MeasurableSpace Ω] in
theorem one_add_mul_side_nonneg {h : Ω → ℝ} (h1 : ∀ v, |h v| ≤ 1) (r : Ω × I) :
    0 ≤ 1 + h r.1 * side r.2 := by
  have : |h r.1 * side r.2| ≤ 1 := by
    rw [abs_mul]; exact unit_mul_le (h1 _) (abs_nonneg _) (abs_side_le _)
  linarith [(abs_le.1 this).1]

omit [MeasurableSpace Ω] in
theorem coinTilt_nonneg {h : Ω → ℝ} (h1 : ∀ v, |h v| ≤ 1) {m : ℕ} (x : Fin m → Ω × I) :
    0 ≤ coinTilt h x := Finset.prod_nonneg fun i _ => one_add_mul_side_nonneg h1 (x i)

theorem measurable_tiltFactor {h : Ω → ℝ} (hh : Measurable h) :
    Measurable fun r : Ω × I => 1 + h r.1 * side r.2 :=
  measurable_const.add ((hh.comp measurable_fst).mul (measurable_side.comp measurable_snd))

theorem measurable_coinTilt {h : Ω → ℝ} (hh : Measurable h) (m : ℕ) :
    Measurable (coinTilt h : (Fin m → Ω × I) → ℝ) :=
  Finset.measurable_prod _ fun i _ => (measurable_tiltFactor hh).comp (measurable_pi_apply i)

omit [MeasurableSpace Ω] in
theorem coinTilt_le {h : Ω → ℝ} (h1 : ∀ v, |h v| ≤ 1) {m : ℕ} (x : Fin m → Ω × I) :
    coinTilt h x ≤ 2 ^ m := by
  have : ∀ i ∈ Finset.univ, 1 + h (x i).1 * side (x i).2 ≤ 2 := fun i _ => by
    have : |h (x i).1 * side (x i).2| ≤ 1 := by
      rw [abs_mul]; exact unit_mul_le (h1 _) (abs_nonneg _) (abs_side_le _)
    linarith [(abs_le.1 this).2]
  simpa [coinTilt] using
    Finset.prod_le_prod₀ (fun i _ => one_add_mul_side_nonneg h1 (x i)) this

theorem integrable_coinTilt {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) (m : ℕ) :
    Integrable (coinTilt h) (coinLog μ m) :=
  integrable_of_mem_Icc (measurable_coinTilt hh m) fun x => ⟨coinTilt_nonneg h1 x, coinTilt_le h1 x⟩

/-- **The law of a log with yes/no outcomes.** It has the density `coinTilt h` with respect to the
log of a fair coin. -/
theorem logLaw_coinRule {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) (m : ℕ) :
    logLaw μ id (coinRule h) m =
      (coinLog μ m).withDensity fun x => ENNReal.ofReal (coinTilt h x) := by
  have := isMarkovKernel_coinRule hh h1
  have key : recordLaw μ id (coinRule h) =
      (recordLaw μ id fairCoinRule).withDensity fun r => ENNReal.ofReal (1 + h r.1 * side r.2) := by
    simp only [recordLaw, Prod.map_id, Measure.map_id]
    have : IsMarkovKernel (Kernel.withDensity (fairCoinRule : Kernel Ω I)
      fun v y => ENNReal.ofReal (1 + h v * side y)) := isMarkovKernel_coinRule hh h1
    exact Measure.compProd_withDensity (measurable_coinDensity hh)
  have : SigmaFinite ((recordLaw μ id fairCoinRule).withDensity
      fun r : Ω × I => ENNReal.ofReal (1 + h r.1 * side r.2)) := by rw [← key]; infer_instance
  unfold coinLog logLaw
  rw [key, pi_withDensity (fun _ => recordLaw μ id fairCoinRule)
    fun _ => (measurable_tiltFactor hh).ennreal_ofReal]
  congr 1
  ext x
  rw [coinTilt, ENNReal.ofReal_prod_of_nonneg fun i _ => one_add_mul_side_nonneg h1 (x i)]

theorem integral_logLaw_coinRule {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) (m : ℕ)
    (F : (Fin m → Ω × I) → ℝ) :
    ∫ x, F x ∂logLaw μ id (coinRule h) m = ∫ x, coinTilt h x * F x ∂coinLog μ m := by
  rw [logLaw_coinRule hh h1, integral_withDensity_eq_integral_toReal_smul
    (measurable_coinTilt hh m).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (coinTilt_nonneg h1 x)]

/-- The mean of a function of one record of a fair coin. -/
theorem integral_coinRecord {f : Ω × I → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ r, |f r| ≤ C) :
    ∫ r, f r ∂recordLaw μ id fairCoinRule = ∫ v, (f (v, 0) + f (v, 1)) / 2 ∂μ := by
  rw [integral_recordLaw μ measurable_id _ hf hC]
  simp_rw [integral_fairCoin, id]

/-- **Products over the records.** The mean of `∏ᵢ f (rᵢ)` over the log of a fair coin is a power of
the mean for one record. -/
theorem integral_coinLog_prod {f : Ω × I → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ r, |f r| ≤ C)
    (m : ℕ) : ∫ x, ∏ i, f (x i) ∂coinLog μ m = (∫ v, (f (v, 0) + f (v, 1)) / 2 ∂μ) ^ m := by
  rw [coinLog, logLaw, integral_fintype_prod_eq_pow, integral_coinRecord hf hC, Fintype.card_fin]

theorem integral_coinTilt {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1) (m : ℕ) :
    ∫ x, coinTilt h x ∂coinLog μ m = 1 := by
  have := isMarkovKernel_coinRule hh h1
  have := integral_logLaw_coinRule (μ := μ) hh h1 m fun _ => 1
  simpa using this.symm

end Reference

end BestPolicyValue.Causal.LogValue
