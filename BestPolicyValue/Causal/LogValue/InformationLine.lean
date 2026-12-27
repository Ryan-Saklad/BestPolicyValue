module

public import BestPolicyValue.Causal.LogValue.Floor
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # A line of rules, and the information of one record about the place on it

For a function `w` of the context with values between `0` and `1`, look at the rules under which the
outcome is `1` with probability `(1 + z w) / 2`, for `|z| ≤ b < 1`. The mean under the plan is
`1/2 + z W / 2`, where `W` is the mean of `w` under the plan. One record has at most the information
`E[w²] / (1 - b²)` about `z`.

* `hasDerivAt_lineMean`: the mean of an answer changes with `z` at the rate of its covariance with
  the score.
* `line_bound`: an answer with a root mean squared error of at most `R` on the whole line satisfies
  `W / 2 ≤ R (√(m E[w²] / (1 - b²)) + 1 / b)`. By the mean value theorem there is a place at which
  the bias falls at most at the rate `R / b`, and there the information inequality applies.
* `line_le_leastError`: the lower bound for the least error that follows.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The Cauchy-Schwarz inequality for means. -/
theorem sq_integral_mul_le {P : Measure X} {f g : X → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, f x * g x ∂P) ^ 2 ≤ (∫ x, f x ^ 2 ∂P) * ∫ x, g x ^ 2 ∂P := by
  have hfg : Integrable (fun x => f x * g x) P := hf.integrable_mul hg
  have h (t : ℝ) : 0 ≤ (∫ x, g x ^ 2 ∂P) * (t * t) + (2 * ∫ x, f x * g x ∂P) * t +
      ∫ x, f x ^ 2 ∂P := by
    have h0 : 0 ≤ ∫ x, (t * g x + f x) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (t * g x + f x) ^ 2 = t * t * g x ^ 2 + 2 * t * (f x * g x) + f x ^ 2 :=
      fun x => by ring
    simp_rw [e] at h0
    have hi : Integrable (fun x => t * t * g x ^ 2 + 2 * t * (f x * g x)) P :=
      (hg.integrable_sq.const_mul _).add (hfg.const_mul _)
    rw [integral_add hi hf.integrable_sq,
      integral_add (hg.integrable_sq.const_mul _) (hfg.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

theorem integrable_of_abs_le {P : Measure X} [IsFiniteMeasure P] {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g P :=
  (memLp_two_of_bound hg hC).integrable one_le_two

/-- The mean over the outcome of a coin. -/
theorem integral_coinRule_apply {h : Ω → ℝ} (hh : Measurable h) (h1 : ∀ v, |h v| ≤ 1)
    (F : I → ℝ) (v : Ω) :
    ∫ y, F y ∂coinRule h v = ((1 - h v) * F 0 + (1 + h v) * F 1) / 2 := by
  have hm : Measurable fun y : I => ENNReal.ofReal (1 + h v * side y) :=
    (measurable_const.add (measurable_side.const_mul _)).ennreal_ofReal
  have hv := abs_le.1 (h1 v)
  rw [coinRule, Kernel.withDensity_apply _ (measurable_coinDensity hh),
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_fairCoin]
  simp only [side_zero, side_one, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-! ### The score -/

/-- The rule at the place `z` of the line: the outcome is `1` with probability
`(1 + z w v) / 2`. -/
abbrev lineRule (w : Ω → ℝ) (z : ℝ) : Kernel Ω I := coinRule fun v => z * w v

/-- The score of one record at the place `z`. -/
def recordScore (w : Ω → ℝ) (z : ℝ) (r : Ω × I) : ℝ :=
  w r.1 * side r.2 / (1 + z * w r.1 * side r.2)

/-- The score of a log at the place `z`. -/
def logScore (w : Ω → ℝ) (z : ℝ) {m : ℕ} (x : Fin m → Ω × I) : ℝ := ∑ i, recordScore w z (x i)

section Line

variable {w : Ω → ℝ} (hw : Measurable w) (w01 : ∀ v, w v ∈ Icc (0 : ℝ) 1) {m : ℕ}

omit [MeasurableSpace Ω] in
include w01 in
theorem abs_line_le {z : ℝ} (hz : |z| ≤ 1) (v : Ω) : |z * w v| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (w01 v).1]; exact unit_mul_le hz (w01 v).1 (w01 v).2

omit [MeasurableSpace Ω] in
include w01 in
theorem abs_mul_side_le (r : Ω × I) : |w r.1 * side r.2| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (w01 r.1).1]
  exact unit_mul_le (w01 r.1).2 (abs_nonneg _) (abs_side_le _)

omit [MeasurableSpace Ω] in
include w01 in
theorem lineFactor_ge {z c : ℝ} (hz : |z| ≤ c) (r : Ω × I) :
    1 - c ≤ 1 + z * w r.1 * side r.2 := by
  have h : |z * (w r.1 * side r.2)| ≤ c := by
    rw [abs_mul]
    calc |z| * |w r.1 * side r.2| ≤ |z| * 1 :=
          mul_le_mul_of_nonneg_left (abs_mul_side_le w01 r) (abs_nonneg _)
      _ ≤ c := by linarith
  have := (abs_le.1 h).1
  rw [mul_assoc]; linarith

include hw in
theorem measurable_recordScore (z : ℝ) : Measurable (recordScore w z) := by
  have h1 : Measurable fun r : Ω × I => w r.1 := hw.comp measurable_fst
  have h2 : Measurable fun r : Ω × I => side r.2 := measurable_side.comp measurable_snd
  unfold recordScore
  exact (h1.mul h2).div (measurable_const.add ((h1.const_mul z).mul h2))

include hw in
theorem measurable_logScore (z : ℝ) : Measurable (logScore w z : (Fin m → Ω × I) → ℝ) :=
  Finset.measurable_sum _ fun i _ => (measurable_recordScore hw z).comp (measurable_pi_apply i)

omit [MeasurableSpace Ω] in
include w01 in
theorem abs_recordScore_le {z c : ℝ} (hz : |z| ≤ c) (hc : c < 1) (r : Ω × I) :
    |recordScore w z r| ≤ 1 / (1 - c) := by
  have h1 := lineFactor_ge w01 hz r
  have h2 : 0 < 1 + z * w r.1 * side r.2 := by linarith
  rw [recordScore, abs_div, abs_of_pos h2]
  exact div_le_div₀ zero_le_one (abs_mul_side_le w01 r) (by linarith) h1

omit [MeasurableSpace Ω] in
include w01 in
theorem abs_logScore_le {z c : ℝ} (hz : |z| ≤ c) (hc : c < 1) (x : Fin m → Ω × I) :
    |logScore w z x| ≤ m * (1 / (1 - c)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_recordScore_le w01 hz hc (x i)).trans ?_
  simp

omit [MeasurableSpace Ω] in
include w01 in
/-- The density changes with `z` at the rate of its product with the score. -/
theorem hasDerivAt_coinTilt {z : ℝ} (hz : |z| < 1) (x : Fin m → Ω × I) :
    HasDerivAt (fun z => coinTilt (fun v => z * w v) x)
      (coinTilt (fun v => z * w v) x * logScore w z x) z := by
  classical
  have h (i : Fin m) : HasDerivAt (fun z : ℝ => 1 + z * w (x i).1 * side (x i).2)
      (w (x i).1 * side (x i).2) z := by
    simpa [mul_assoc] using ((hasDerivAt_id z).mul_const (w (x i).1 * side (x i).2)).const_add 1
  have := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h i
  refine this.congr_deriv ?_
  rw [logScore, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : 1 + z * w (x i).1 * side (x i).2 ≠ 0 := by
    have := lineFactor_ge w01 le_rfl (x i) (z := z)
    linarith
  rw [coinTilt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), recordScore, smul_eq_mul]
  field_simp

include hw w01 in
/-- **The mean of an answer along the line.** It changes with `z` at the rate of the mean of the
answer times the score. -/
theorem hasDerivAt_lineMean {μ : Measure Ω} [IsProbabilityMeasure μ] {f : (Fin m → Ω × I) → ℝ}
    (hf : Measurable f) (f01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun z => ∫ x, coinTilt (fun v => z * w v) x * f x ∂coinLog μ m)
      (∫ x, coinTilt (fun v => z * w v) x * (logScore w z x * f x) ∂coinLog μ m) z := by
  set c := (1 + |z|) / 2 with hc
  have c1 : c < 1 := by rw [hc]; linarith
  have zc : |z| < c := by rw [hc]; linarith
  have hs : Ioo (-c) c ∈ 𝓝 z := Ioo_mem_nhds (abs_lt.1 zc).1 (abs_lt.1 zc).2
  have tm (z : ℝ) : Measurable (coinTilt (fun v => z * w v) : (Fin m → Ω × I) → ℝ) :=
    measurable_coinTilt (hw.const_mul z) m
  have tb {z : ℝ} (hz : |z| ≤ 1) (x : Fin m → Ω × I) : |coinTilt (fun v => z * w v) x| ≤ 2 ^ m := by
    rw [abs_of_nonneg (coinTilt_nonneg (abs_line_le w01 hz) x)]
    exact coinTilt_le (abs_line_le w01 hz) x
  have fb (x) : |f x| ≤ 1 := by rw [abs_of_nonneg (f01 x).1]; exact (f01 x).2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-c) c)
    (F' := fun z x => coinTilt (fun v => z * w v) x * (logScore w z x * f x))
    (bound := fun _ => 2 ^ m * (m * (1 / (1 - c)))) hs
    (.of_forall fun z => ((tm z).mul hf).aestronglyMeasurable) ?_
    ((tm z).mul ((measurable_logScore hw z).mul hf)).aestronglyMeasurable
    (.of_forall fun x y hy => ?_) (integrable_const _) (.of_forall fun x y hy => ?_)).2
  · refine integrable_of_abs_le ((tm z).mul hf) (C := 2 ^ m) fun x => ?_
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (tb hz.le x) (fb x) (abs_nonneg _) (by positivity)).trans (by simp)
  · have hy' : |y| ≤ c := (abs_lt.2 hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul (tb (hy'.trans c1.le) x) ?_ (by positivity) (by positivity)
    calc |logScore w y x| * |f x| ≤ |logScore w y x| * 1 :=
          mul_le_mul_of_nonneg_left (fb x) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact abs_logScore_le w01 hy' c1 x
  · have hy' : |y| < 1 := (abs_lt.2 hy).trans c1
    simpa [mul_assoc] using (hasDerivAt_coinTilt w01 hy' x).mul_const (f x)

include hw w01 in
/-- The score of a record has the mean `0`, and its mean square is at most `E[w²] / (1 - b²)`. -/
theorem integral_recordScore {μ : Measure Ω} [IsProbabilityMeasure μ] {z b : ℝ} (hz : |z| ≤ b)
    (hb : b < 1) :
    ∫ r, recordScore w z r ∂recordLaw μ id (lineRule w z) = 0 ∧
    ∫ r, recordScore w z r ^ 2 ∂recordLaw μ id (lineRule w z) ≤
      (∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2) := by
  have z1 : |z| ≤ 1 := hz.trans hb.le
  have b0 : 0 ≤ b := (abs_nonneg z).trans hz
  have hh := hw.const_mul z
  have h1 := abs_line_le w01 z1
  have := isMarkovKernel_coinRule hh h1
  have sm := measurable_recordScore hw z
  have sb := abs_recordScore_le w01 hz hb
  have facts (v : Ω) : 1 - b ≤ 1 + z * w v ∧ 1 - b ≤ 1 - z * w v ∧ (z * w v) ^ 2 ≤ b ^ 2 := by
    have e1 := lineFactor_ge w01 hz (v, 1)
    have e2 := lineFactor_ge w01 hz (v, 0)
    simp only [side_one, side_zero] at e1 e2
    refine ⟨by linarith, by linarith, ?_⟩
    exact sq_le_sq' (by linarith) (by linarith)
  have at0 (v : Ω) : recordScore w z (id v, 0) = -(w v / (1 - z * w v)) := by
    simp only [recordScore, side_zero, id]
    rw [show 1 + z * w v * -1 = 1 - z * w v by ring]; ring
  have at1 (v : Ω) : recordScore w z (id v, 1) = w v / (1 + z * w v) := by
    simp only [recordScore, side_one, id, mul_one]
  constructor
  · rw [integral_recordLaw μ measurable_id _ sm sb]
    simp_rw [integral_coinRule_apply hh h1]
    rw [integral_eq_zero_of_ae (.of_forall fun v => ?_)]
    have := facts v
    have h2 : 1 + z * w v ≠ 0 := by linarith
    have h3 : 1 - z * w v ≠ 0 := by linarith
    change ((1 - z * w v) * recordScore w z (id v, 0) +
      (1 + z * w v) * recordScore w z (id v, 1)) / 2 = 0
    rw [at0, at1, mul_neg, mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h2]
    ring
  · rw [integral_recordLaw μ measurable_id _ (sm.pow_const 2) (C := (1 / (1 - b)) ^ 2) fun r => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (sb r) 2]
    have inner (v : Ω) : ∫ y, recordScore w z (id v, y) ^ 2 ∂lineRule w z v =
        ((1 - z * w v) * recordScore w z (id v, 0) ^ 2 +
          (1 + z * w v) * recordScore w z (id v, 1) ^ 2) / 2 :=
      integral_coinRule_apply hh h1 (fun y => recordScore w z (id v, y) ^ 2) v
    simp_rw [inner]
    rw [← integral_div]
    have b2 : 0 < 1 - b ^ 2 := by nlinarith
    have eq (v : Ω) : ((1 - z * w v) * recordScore w z (id v, 0) ^ 2 +
        (1 + z * w v) * recordScore w z (id v, 1) ^ 2) / 2 =
        w v ^ 2 / (1 - (z * w v) ^ 2) := by
      have := facts v
      rw [at0, at1]
      generalize z * w v = t at *
      have h2 : 1 + t ≠ 0 := by linarith
      have h3 : 1 - t ≠ 0 := by linarith
      have h5 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      rw [h5]
      field_simp
      ring
    simp_rw [eq]
    have le (v : Ω) : w v ^ 2 / (1 - (z * w v) ^ 2) ≤ w v ^ 2 / (1 - b ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) b2 (by linarith [(facts v).2.2])
    have sq1 (v : Ω) : w v ^ 2 ≤ 1 := pow_le_one₀ (w01 v).1 (w01 v).2
    refine integral_mono_of_nonneg (.of_forall fun v => ?_)
      ((integrable_of_abs_le (hw.pow_const 2) (C := 1) fun v => ?_).div_const _) (.of_forall le)
    · exact div_nonneg (sq_nonneg _) (by nlinarith [(facts v).2.2])
    · rw [abs_of_nonneg (sq_nonneg _)]; exact sq1 v

include hw w01 in
/-- The score of a log has the mean `0`, and its mean square is at most `m E[w²] / (1 - b²)`. -/
theorem integral_logScore {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : 0 < m) {z b : ℝ}
    (hz : |z| ≤ b) (hb : b < 1) :
    ∫ x, logScore w z x ∂logLaw μ id (lineRule w z) m = 0 ∧
    ∫ x, logScore w z x ^ 2 ∂logLaw μ id (lineRule w z) m ≤
      m * (∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2) := by
  have z1 : |z| ≤ 1 := hz.trans hb.le
  have := isMarkovKernel_coinRule (hw.const_mul z) (abs_line_le w01 z1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have sm := measurable_recordScore hw z
  have sb := abs_recordScore_le w01 hz hb
  obtain ⟨i1, i2⟩ := integral_recordScore hw w01 (μ := μ) hz hb
  have h2 : MemLp (recordScore w z) 2 (recordLaw μ id (lineRule w z)) := memLp_two_of_bound sm sb
  have hi (i : Fin m) : Integrable (fun x : Fin m → Ω × I => recordScore w z (x i))
      (logLaw μ id (lineRule w z) m) := integrable_comp_eval (h2.integrable one_le_two)
  constructor
  · unfold logScore
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [logLaw, integral_comp_eval (μ := fun _ : Fin m => recordLaw μ id (lineRule w z))
      sm.aestronglyMeasurable, i1]
  · have e : ∀ x : Fin m → Ω × I, logScore w z x ^ 2 =
        (m : ℝ) ^ 2 * ((∑ i, recordScore w z (x i)) / m - 0) ^ 2 := fun x => by
      rw [logScore]; field_simp; ring
    simp_rw [e]
    rw [integral_const_mul, logLaw, integral_sq_mean hm h2, i1]
    have hv := (variance_le_expectation_sq sm.aestronglyMeasurable).trans i2
    calc (m : ℝ) ^ 2 * ((0 - 0) ^ 2 + Var[recordScore w z; recordLaw μ id (lineRule w z)] / m)
        = m * Var[recordScore w z; recordLaw μ id (lineRule w z)] := by field_simp; ring
      _ ≤ m * ((∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2)) := mul_le_mul_of_nonneg_left hv hm'.le
      _ = _ := by ring

include hw w01 in
/-- **The bound along the line.** -/
theorem line_bound {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : 0 < m)
    {f : (Fin m → Ω × I) → ℝ} (hf : Measurable f) (f01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {b R : ℝ}
    (b0 : 0 < b) (b1 : b < 1) (R0 : 0 ≤ R)
    (hR : ∀ z ∈ Icc (-b) b,
      ∫ x, (f x - planValue ν (lineRule w z)) ^ 2 ∂logLaw μ id (lineRule w z) m ≤ R ^ 2) :
    (∫ v, w v ∂ν) / 2 ≤ R * (√(m * (∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2)) + 1 / b) := by
  set W := ∫ v, w v ∂ν with hW
  set J := m * (∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2) with hJ
  have J0 : 0 ≤ J := div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun v => sq_nonneg _))
    (by nlinarith)
  have θ {z : ℝ} (hz : |z| ≤ 1) : planValue ν (lineRule w z) = 1 / 2 + z * W / 2 := by
    rw [planValue_coinRule (hw.const_mul z) (abs_line_le w01 hz), integral_const_mul]
  set B : ℝ → ℝ := fun z =>
    ∫ x, coinTilt (fun v => z * w v) x * f x ∂coinLog μ m - (1 / 2 + z * W / 2) with hB
  set D : ℝ → ℝ := fun z =>
    ∫ x, coinTilt (fun v => z * w v) x * (logScore w z x * f x) ∂coinLog μ m with hD
  have fb (x) : |f x| ≤ 1 := by rw [abs_of_nonneg (f01 x).1]; exact (f01 x).2
  have fθ {z : ℝ} (hz : |z| ≤ 1) (x) : |f x - planValue ν (lineRule w z)| ≤ 1 := by
    have := isMarkovKernel_coinRule (hw.const_mul z) (abs_line_le w01 hz)
    have h2 := planValue_mem (ν := ν) (lineRule w z)
    rw [abs_le]; constructor <;> linarith [(f01 x).1, (f01 x).2, h2.1, h2.2]
  -- the bias is never larger than the error
  have bias (z : ℝ) (hz : z ∈ Icc (-b) b) : |B z| ≤ R := by
    have hz1 : |z| ≤ 1 := (abs_le.2 hz).trans b1.le
    have := isMarkovKernel_coinRule (hw.const_mul z) (abs_line_le w01 hz1)
    have e : B z = ∫ x, (f x - planValue ν (lineRule w z)) ∂logLaw μ id (lineRule w z) m := by
      rw [integral_sub (integrable_of_abs_le hf fb) (integrable_const _),
        integral_logLaw_coinRule (hw.const_mul z) (abs_line_le w01 hz1), θ hz1, hB]
      simp
    refine abs_le_of_sq_le_sq ?_ R0
    rw [e]
    exact (sq_integral_le (memLp_two_of_bound (hf.sub_const _) (fθ hz1))).trans (hR z hz)
  -- the derivative of the bias
  have der (z : ℝ) (hz : |z| < 1) : HasDerivAt B (D z - W / 2) z := by
    refine (hasDerivAt_lineMean hw w01 hf f01 hz).sub ?_
    simpa [mul_div_assoc] using ((hasDerivAt_id z).mul_const (W / 2)).const_add (1 / 2)
  obtain ⟨z, hz, hzB⟩ := exists_hasDerivAt_eq_slope B (fun z => D z - W / 2) (a := -b) (b := b)
    (by linarith) (fun z hz => (der z ((abs_le.2 hz).trans_lt b1)).continuousAt.continuousWithinAt)
    fun z hz => der z ((abs_lt.2 hz).trans b1)
  have hzb : |z| ≤ b := (abs_lt.2 hz).le
  have hz1 : |z| ≤ 1 := hzb.trans b1.le
  have slope : -(R / b) ≤ D z - W / 2 := by
    rw [hzB, show b - -b = 2 * b by ring, le_div_iff₀ (by positivity)]
    have h1 := (abs_le.1 (bias b ⟨by linarith, le_rfl⟩)).1
    have h2 := (abs_le.1 (bias (-b) ⟨le_rfl, by linarith⟩)).2
    have : -(R / b) * (2 * b) = -R - R := by field_simp; ring
    linarith
  -- the information inequality at this place
  have := isMarkovKernel_coinRule (hw.const_mul z) (abs_line_le w01 hz1)
  obtain ⟨s1, s2⟩ := integral_logScore hw w01 (μ := μ) hm hzb b1
  have sL := memLp_two_of_bound (P := logLaw μ id (lineRule w z) m) (measurable_logScore hw z)
    (abs_logScore_le w01 hzb b1)
  have fL := memLp_two_of_bound (P := logLaw μ id (lineRule w z) m)
    (hf.sub_const (planValue ν (lineRule w z))) (fθ hz1)
  have eD : D z = ∫ x, logScore w z x * (f x - planValue ν (lineRule w z))
      ∂logLaw μ id (lineRule w z) m := by
    have h1 : Integrable (fun x => logScore w z x * f x) (logLaw μ id (lineRule w z) m) :=
      sL.integrable_mul (memLp_two_of_bound hf fb)
    simp_rw [mul_sub]
    rw [integral_sub h1 ((sL.integrable one_le_two).mul_const _), integral_mul_const, s1,
      zero_mul, sub_zero, integral_logLaw_coinRule (hw.const_mul z) (abs_line_le w01 hz1)]
  have cs := sq_integral_mul_le sL fL
  rw [← eD] at cs
  have hDJ : D z ≤ √J * R := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt J0]
    exact cs.trans (mul_le_mul s2 (hR z ⟨hz.1.le, hz.2.le⟩)
      (integral_nonneg fun x => sq_nonneg _) J0)
  have : R * (√J + 1 / b) = √J * R + R / b := by ring
  rw [this]; linarith

include hw w01 in
/-- **A lower bound from a line of rules.** -/
theorem line_le_leastError {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : 0 < m) {b : ℝ} (b0 : 0 < b) (b1 : b < 1) :
    ENNReal.ofReal ((∫ v, w v ∂ν) / 2 / (√(m * (∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2)) + 1 / b)) ≤
      leastError μ ν id m := by
  set d := √(m * (∫ v, w v ^ 2 ∂μ) / (1 - b ^ 2)) + 1 / b with hd
  have d0 : 0 < d := by positivity
  by_cases htop : leastError μ ν id m = ∞
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rcases le_or_gt a 0 with h0 | h0
  · exact h0.trans ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_leastError_id h0.le fun f hf f01 => ?_
  by_contra hcon
  have hlt (z : ℝ) (hz : z ∈ Icc (-b) b) :
      ∫ x, (f x - planValue ν (lineRule w z)) ^ 2 ∂logLaw μ id (lineRule w z) m ≤ a ^ 2 := by
    by_contra hz'
    exact hcon ⟨_, isMarkovKernel_coinRule (hw.const_mul z)
      (abs_line_le w01 ((abs_le.2 hz).trans b1.le)), (not_le.1 hz').le⟩
  have := line_bound hw w01 (μ := μ) (ν := ν) hm hf f01 b0 b1 h0.le hlt
  rw [lt_div_iff₀ d0] at ha
  exact absurd this (not_le.2 ha)

end Line

end BestPolicyValue.Causal.LogValue
