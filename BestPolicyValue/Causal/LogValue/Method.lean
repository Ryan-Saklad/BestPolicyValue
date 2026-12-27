module

public import BestPolicyValue.Causal.LogValue.Ratio
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! # Weighted means of the records

A method gives the record `(o, y)` the number `(y - 1/2) L(o) ρ(o)` with a share `ρ` between `0` and
`1`, and answers with `1/2` plus the mean of these numbers. The share says how much of a context is
kept. It has to be `0` where `L = ∞`.

* `integral_sq_mean`: the mean squared error of a mean of independent draws.
* `squaredError_keepMethod_le`: the mean squared error of the method is at most
  `((E* (1 - ρ))² + E[(L ρ)²] / m) / 4`.
* `leastError_le_scale`: keeping exactly the contexts with `L ≤ m e` gives the error `e / 2`.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

variable {Ω O R X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace R]
  [MeasurableSpace X]

/-! ### The mean of independent draws -/

/-- The mean squared error of the mean of `m` independent draws is the squared bias plus the
variance of one draw over `m`. -/
theorem integral_sq_mean {P : Measure R} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {w : R → ℝ}
    (hw : MemLp w 2 P) (a : ℝ) :
    ∫ x, ((∑ i, w (x i)) / m - a) ^ 2 ∂Measure.pi (fun _ : Fin m => P) =
      (∫ r, w r ∂P - a) ^ 2 + Var[w; P] / m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set Q := Measure.pi (fun _ : Fin m => P) with hQ
  set Z : (Fin m → R) → ℝ := ∑ i, fun x : Fin m → R => w (x i) with hZ
  have hi (i : Fin m) : MemLp (fun x : Fin m → R => w (x i)) 2 Q :=
    hw.comp_measurePreserving (measurePreserving_eval _ i)
  have hZ2 : MemLp Z 2 Q := memLp_finsetSum' _ fun i _ => hi i
  have hZi : Integrable Z Q := hZ2.integrable one_le_two
  have hZs : Integrable (fun x => Z x ^ 2) Q := hZ2.integrable_sq
  have mean : ∫ x, Z x ∂Q = m * ∫ r, w r ∂P := by
    have e : ∀ x, Z x = ∑ i, w (x i) := fun x => by simp [hZ]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => (hi i).integrable one_le_two]
    have hc (i : Fin m) : ∫ x : Fin m → R, w (x i) ∂Q = ∫ r, w r ∂P :=
      integral_comp_eval (μ := fun _ : Fin m => P) hw.aestronglyMeasurable
    simp_rw [hc]
    simp
  have var : Var[Z; Q] = m * Var[w; P] := by
    rw [hZ, hQ, variance_sum_pi fun _ => hw]
    simp
  have sq : ∫ x, Z x ^ 2 ∂Q = m * Var[w; P] + (m * ∫ r, w r ∂P) ^ 2 := by
    have := variance_eq_sub hZ2
    rw [var, mean] at this
    simp only [Pi.pow_apply] at this
    linarith
  have expand : ∀ x : Fin m → R, ((∑ i, w (x i)) / m - a) ^ 2 =
      (1 / (m : ℝ) ^ 2) * Z x ^ 2 - (2 * a / m) * Z x + a ^ 2 := fun x => by
    rw [show Z x = ∑ i, w (x i) by simp [hZ]]
    field_simp
    ring
  simp_rw [expand]
  have hi1 : Integrable (fun x => 1 / (m : ℝ) ^ 2 * Z x ^ 2 - 2 * a / m * Z x) Q :=
    (hZs.const_mul _).sub (hZi.const_mul _)
  rw [integral_add hi1 (integrable_const _), integral_sub (hZs.const_mul _) (hZi.const_mul _),
    integral_const_mul, integral_const_mul, sq, mean]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-! ### The law of the records -/

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (obs : Ω → O) (κ : Kernel Ω I)
    [IsMarkovKernel κ] : IsProbabilityMeasure (recordLaw μ obs κ) := by
  unfold recordLaw; infer_instance

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (obs : Ω → O) (κ : Kernel Ω I)
    [IsMarkovKernel κ] (m : ℕ) : IsProbabilityMeasure (logLaw μ obs κ m) := by
  unfold logLaw; infer_instance

/-- The mean of a bounded function of a record: first over the outcome, then over the context. -/
theorem integral_recordLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O}
    (hobs : Measurable obs) (κ : Kernel Ω I) [IsMarkovKernel κ] {f : O × I → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ r, |f r| ≤ C) :
    ∫ r, f r ∂recordLaw μ obs κ = ∫ v, ∫ y, f (obs v, y) ∂κ v ∂μ := by
  have hmap : Measurable (Prod.map obs id : Ω × I → O × I) := hobs.prodMap measurable_id
  rw [recordLaw, integral_map hmap.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd]
  · rfl
  · exact Integrable.of_bound (hf.comp hmap).aestronglyMeasurable C
      (.of_forall fun r => by simpa using hC _)

/-- A measurable method without a random draw of its own has the usual mean squared error. -/
theorem squaredError_deterministic (P : Measure X) {f : X → ℝ} (hf : Measurable f) (θ : ℝ) :
    squaredError P (Kernel.deterministic f hf) θ = ∫⁻ x, ENNReal.ofReal ((f x - θ) ^ 2) ∂P := by
  unfold squaredError
  refine lintegral_congr fun x => ?_
  rw [Kernel.deterministic_apply, lintegral_dirac' _ (by fun_prop)]

theorem ofReal_sq_rpow {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq ha]

/-- One method with a small mean squared error in every case bounds the least error. -/
theorem minimaxError_le {S : Set (Measure X × ℝ)} (T : Kernel X ℝ) [hT : IsMarkovKernel T] {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ p ∈ S, squaredError p.1 T p.2 ≤ ENNReal.ofReal (a ^ 2)) :
    minimaxError S ≤ ENNReal.ofReal a := by
  refine iInf₂_le_of_le T hT (iSup₂_le fun p hp => ?_)
  rw [← ofReal_sq_rpow ha]
  exact ENNReal.rpow_le_rpow (h p hp) (by norm_num)

/-! ### The weighted mean -/

/-- The number that the method gives to one record. -/
def keepWeight (ℓ : O → ℝ≥0∞) (ρ : O → ℝ) (r : O × I) : ℝ :=
  ((r.2 : ℝ) - 1 / 2) * ((ℓ r.1).toReal * ρ r.1)

/-- One half plus the mean of the numbers of the records. -/
def keepMethod (ℓ : O → ℝ≥0∞) (ρ : O → ℝ) {m : ℕ} (x : Fin m → O × I) : ℝ :=
  1 / 2 + (∑ i, keepWeight ℓ ρ (x i)) / m

theorem measurable_keepWeight {ℓ : O → ℝ≥0∞} (hℓ : Measurable ℓ) {ρ : O → ℝ} (hρ : Measurable ρ) :
    Measurable (keepWeight ℓ ρ) := by
  have h1 : Measurable fun r : O × I => (ℓ r.1).toReal := (hℓ.comp measurable_fst).ennreal_toReal
  have h2 : Measurable fun r : O × I => ρ r.1 := hρ.comp measurable_fst
  have h3 : Measurable fun r : O × I => ((r.2 : ℝ) - 1 / 2) :=
    (measurable_subtype_coe.comp measurable_snd).sub_const _
  exact h3.mul (h1.mul h2)

theorem measurable_keepMethod {ℓ : O → ℝ≥0∞} (hℓ : Measurable ℓ) {ρ : O → ℝ} (hρ : Measurable ρ)
    (m : ℕ) : Measurable (keepMethod ℓ ρ : (Fin m → O × I) → ℝ) := by
  have := measurable_keepWeight hℓ hρ
  unfold keepMethod
  fun_prop

theorem abs_coe_sub_half_le (y : I) : |(y : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> linarith [y.2.1, y.2.2]

omit [MeasurableSpace O] in
theorem abs_keepWeight_le {ℓ : O → ℝ≥0∞} {ρ : O → ℝ} {T : ℝ}
    (hT : ∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) (r : O × I) : |keepWeight ℓ ρ r| ≤ T / 2 := by
  unfold keepWeight
  rw [abs_mul, abs_of_nonneg (hT r.1).1]
  have := mul_le_mul (abs_coe_sub_half_le r.2) (hT r.1).2 (hT r.1).1 (by norm_num)
  linarith

section Bounds

variable {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {obs : Ω → O}
  {ℓ : O → ℝ≥0∞} {ρ : O → ℝ} {T : ℝ}

/-- The mean of the outcome for a given context lies between `0` and `1`. -/
theorem ruleMean_mem (κ : Kernel Ω I) [IsMarkovKernel κ] (v : Ω) :
    ∫ y, (y : ℝ) ∂κ v ∈ Icc (0 : ℝ) 1 := by
  have hi : Integrable (fun y : I => (y : ℝ)) (κ v) :=
    Integrable.of_mem_Icc 0 1 measurable_subtype_coe.aemeasurable (.of_forall fun y => y.2)
  refine ⟨integral_nonneg fun y => y.2.1, ?_⟩
  have := integral_mono hi (integrable_const 1) fun y => y.2.2
  simpa using this

theorem measurable_ruleMean (κ : Kernel Ω I) [IsMarkovKernel κ] :
    Measurable fun v => ∫ y, (y : ℝ) ∂κ v :=
  (StronglyMeasurable.integral_kernel (κ := κ)
    (measurable_subtype_coe : Measurable ((↑) : I → ℝ)).stronglyMeasurable).measurable

theorem planValue_mem (κ : Kernel Ω I) [IsMarkovKernel κ] : planValue ν κ ∈ Icc (0 : ℝ) 1 := by
  have hi := integrable_of_mem_Icc (ρ := ν) (measurable_ruleMean κ) (ruleMean_mem κ)
  refine ⟨integral_nonneg fun v => (ruleMean_mem κ v).1, ?_⟩
  have := integral_mono hi (integrable_const 1) fun v => (ruleMean_mem κ v).2
  simpa [planValue] using this

omit [IsProbabilityMeasure ν] in
/-- The mean of the number of one record. -/
theorem integral_keepWeight (hobs : Measurable obs) (hℓ : Measurable ℓ)
    (hL : IsRatio μ ν (ℓ ∘ obs)) (hρ : Measurable ρ) (htop : ∀ o, ℓ o = ∞ → ρ o = 0)
    (hT : ∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) (κ : Kernel Ω I) [IsMarkovKernel κ] :
    ∫ r, keepWeight ℓ ρ r ∂recordLaw μ obs κ =
      ∫ v, (∫ y, (y : ℝ) ∂κ v - 1 / 2) * ρ (obs v) ∂ν := by
  rw [integral_recordLaw μ hobs κ (measurable_keepWeight hℓ hρ) (abs_keepWeight_le hT),
    hL.integral (f := fun v => (∫ y, (y : ℝ) ∂κ v - 1 / 2) * ρ (obs v)) fun v hv => by
      simp [htop _ hv]]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have hi : Integrable (fun y : I => (y : ℝ)) (κ v) :=
    Integrable.of_mem_Icc 0 1 measurable_subtype_coe.aemeasurable (.of_forall fun y => y.2)
  simp only [keepWeight, Function.comp_apply]
  rw [integral_mul_const, integral_sub hi (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The mean of the squared number of one record. -/
theorem integral_sq_keepWeight_le (hobs : Measurable obs) (hℓ : Measurable ℓ)
    (hρ : Measurable ρ) (hT : ∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) (κ : Kernel Ω I)
    [IsMarkovKernel κ] :
    ∫ r, keepWeight ℓ ρ r ^ 2 ∂recordLaw μ obs κ ≤
      (∫ v, ((ℓ (obs v)).toReal * ρ (obs v)) ^ 2 ∂μ) / 4 := by
  have hw := measurable_keepWeight hℓ hρ
  have hg : Measurable fun o => ((ℓ o).toReal * ρ o) ^ 2 / 4 :=
    (((hℓ.ennreal_toReal).mul hρ).pow_const 2).div_const 4
  have hgb (o : O) : ((ℓ o).toReal * ρ o) ^ 2 / 4 ∈ Icc 0 (T ^ 2 / 4) :=
    ⟨by positivity, div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hT o).1 (hT o).2 2) (by norm_num)⟩
  have hwb (r : O × I) : |keepWeight ℓ ρ r ^ 2| ≤ (T / 2) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_keepWeight_le hT r) 2
  calc ∫ r, keepWeight ℓ ρ r ^ 2 ∂recordLaw μ obs κ
      ≤ ∫ r, (fun r : O × I => ((ℓ r.1).toReal * ρ r.1) ^ 2 / 4) r ∂recordLaw μ obs κ := by
        refine integral_mono (Integrable.of_bound (hw.pow_const 2).aestronglyMeasurable
          ((T / 2) ^ 2) (.of_forall fun r => by simpa using hwb r))
          (integrable_of_mem_Icc (hg.comp measurable_fst) fun r => hgb r.1) fun r => ?_
        change keepWeight ℓ ρ r ^ 2 ≤ ((ℓ r.1).toReal * ρ r.1) ^ 2 / 4
        unfold keepWeight
        have := abs_le.1 (abs_coe_sub_half_le r.2)
        have h4 : ((r.2 : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
        rw [mul_pow]
        nlinarith [sq_nonneg ((ℓ r.1).toReal * ρ r.1)]
    _ = (∫ v, ((ℓ (obs v)).toReal * ρ (obs v)) ^ 2 ∂μ) / 4 := by
        have hg' : Measurable fun r : O × I => ((ℓ r.1).toReal * ρ r.1) ^ 2 / 4 :=
          hg.comp measurable_fst
        rw [integral_recordLaw μ hobs κ hg' (C := T ^ 2 / 4) fun r => by
          rw [abs_of_nonneg (hgb r.1).1]; exact (hgb r.1).2]
        simp [integral_div]

/-- How far the mean of the numbers is from what is wanted. -/
theorem abs_bias_le (hobs : Measurable obs) (hℓ : Measurable ℓ)
    (hL : IsRatio μ ν (ℓ ∘ obs)) (hρ : Measurable ρ) (h01 : ∀ o, ρ o ∈ Icc (0 : ℝ) 1)
    (htop : ∀ o, ℓ o = ∞ → ρ o = 0) (hT : ∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) (κ : Kernel Ω I)
    [IsMarkovKernel κ] :
    |∫ r, keepWeight ℓ ρ r ∂recordLaw μ obs κ - (planValue ν κ - 1 / 2)| ≤
      (∫ v, (1 - ρ (obs v)) ∂ν) / 2 := by
  have hr := measurable_ruleMean κ
  have hr1 := ruleMean_mem κ
  have hρo : Measurable fun v => ρ (obs v) := hρ.comp hobs
  have i1 : Integrable (fun v => (∫ y, (y : ℝ) ∂κ v - 1 / 2) * ρ (obs v)) ν :=
    integrable_of_mem_Icc (a := -1) (b := 1) ((hr.sub_const _).mul hρo) fun v => by
      have h1 := hr1 v
      have h2 := h01 (obs v)
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have i2 := integrable_of_mem_Icc (ρ := ν) hr hr1
  have i3 : Integrable (fun v => 1 - ρ (obs v)) ν :=
    integrable_of_mem_Icc (a := 0) (b := 1) (measurable_const.sub hρo) fun v =>
      ⟨by linarith [(h01 (obs v)).2], by linarith [(h01 (obs v)).1]⟩
  have eq : ∫ r, keepWeight ℓ ρ r ∂recordLaw μ obs κ - (planValue ν κ - 1 / 2) =
      -∫ v, (∫ y, (y : ℝ) ∂κ v - 1 / 2) * (1 - ρ (obs v)) ∂ν := by
    rw [integral_keepWeight hobs hℓ hL hρ htop hT, planValue]
    have e : ∀ v, (∫ y, (y : ℝ) ∂κ v - 1 / 2) * (1 - ρ (obs v)) =
        (∫ y, (y : ℝ) ∂κ v - 1 / 2) - (∫ y, (y : ℝ) ∂κ v - 1 / 2) * ρ (obs v) := fun v => by ring
    simp_rw [e]
    have i4 : Integrable (fun v => ∫ y, (y : ℝ) ∂κ v - 1 / 2) ν := i2.sub (integrable_const _)
    rw [integral_sub i4 i1, integral_sub i2 (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [eq, abs_neg, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (i3.div_const 2) (.of_forall fun v => ?_))
  change |(∫ y, (y : ℝ) ∂κ v - 1 / 2) * (1 - ρ (obs v))| ≤ (1 - ρ (obs v)) / 2
  have h1 : |∫ y, (y : ℝ) ∂κ v - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [(hr1 v).1, (hr1 v).2]
  have h2 : 0 ≤ 1 - ρ (obs v) := by linarith [(h01 (obs v)).2]
  rw [abs_mul, abs_of_nonneg h2]
  nlinarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The mean squared error of the weighted mean, if the records are independent and follow any
common law `P`. -/
theorem squaredError_keepMethod (hℓ : Measurable ℓ) (hρ : Measurable ρ)
    (hT : ∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) (P : Measure (O × I)) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    squaredError (Measure.pi fun _ : Fin m => P)
        (Kernel.deterministic (keepMethod ℓ ρ) (measurable_keepMethod hℓ hρ m)) θ ≤
      ENNReal.ofReal ((∫ r, keepWeight ℓ ρ r ∂P - (θ - 1 / 2)) ^ 2 +
        (∫ r, keepWeight ℓ ρ r ^ 2 ∂P) / m) := by
  have hw := measurable_keepWeight hℓ hρ
  have hw2 : MemLp (keepWeight ℓ ρ) 2 P :=
    memLp_top_of_bound hw.aestronglyMeasurable (T / 2)
      (.of_forall fun r => by simpa using abs_keepWeight_le hT r) |>.mono_exponent le_top
  have hbdd (x : Fin m → O × I) : (keepMethod ℓ ρ x - θ) ^ 2 =
      ((∑ i, keepWeight ℓ ρ (x i)) / m - (θ - 1 / 2)) ^ 2 := by
    unfold keepMethod; ring
  rw [squaredError_deterministic]
  simp_rw [hbdd]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Q := Measure.pi fun _ : Fin m => P with hQ
  have hint : Integrable (fun x : Fin m → O × I =>
      ((∑ i, keepWeight ℓ ρ (x i)) / m - (θ - 1 / 2)) ^ 2) Q := by
    have hi (i : Fin m) : MemLp (fun x : Fin m → O × I => keepWeight ℓ ρ (x i)) 2 Q :=
      hw2.comp_measurePreserving (measurePreserving_eval _ i)
    have hs : MemLp (fun x : Fin m → O × I => ∑ i, keepWeight ℓ ρ (x i)) 2 Q :=
      memLp_finsetSum _ fun i _ => hi i
    have hc : MemLp (fun _ : Fin m → O × I => θ - 1 / 2) 2 Q := memLp_const _
    have hd : MemLp (fun x : Fin m → O × I => (∑ i, keepWeight ℓ ρ (x i)) / m) 2 Q := by
      simpa [div_eq_inv_mul] using hs.const_mul (m : ℝ)⁻¹
    exact (hd.sub hc).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x => sq_nonneg _), hQ,
    integral_sq_mean hm hw2]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hm'.le))
  exact variance_le_expectation_sq hw.aestronglyMeasurable

/-- **The error of the weighted mean.** The first part comes from what is given up, the second one
from chance. -/
theorem squaredError_keepMethod_le (hobs : Measurable obs) (hℓ : Measurable ℓ)
    (hL : IsRatio μ ν (ℓ ∘ obs)) (hρ : Measurable ρ) (h01 : ∀ o, ρ o ∈ Icc (0 : ℝ) 1)
    (htop : ∀ o, ℓ o = ∞ → ρ o = 0) (hT : ∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) (κ : Kernel Ω I)
    [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) :
    squaredError (logLaw μ obs κ m)
        (Kernel.deterministic (keepMethod ℓ ρ) (measurable_keepMethod hℓ hρ m)) (planValue ν κ) ≤
      ENNReal.ofReal (((∫ v, (1 - ρ (obs v)) ∂ν) ^ 2 +
        (∫ v, ((ℓ (obs v)).toReal * ρ (obs v)) ^ 2 ∂μ) / m) / 4) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (squaredError_keepMethod hℓ hρ hT (recordLaw μ obs κ) hm (planValue ν κ)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have b := abs_bias_le hobs hℓ hL hρ h01 htop hT κ
  have b2 : (∫ r, keepWeight ℓ ρ r ∂recordLaw μ obs κ - (planValue ν κ - 1 / 2)) ^ 2 ≤
      (∫ v, (1 - ρ (obs v)) ∂ν) ^ 2 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at this
    linarith
  have v2 := div_le_div_of_nonneg_right (integral_sq_keepWeight_le (μ := μ) hobs hℓ hρ hT κ) hm'.le
  have : (∫ v, ((ℓ (obs v)).toReal * ρ (obs v)) ^ 2 ∂μ) / 4 / m =
      (∫ v, ((ℓ (obs v)).toReal * ρ (obs v)) ^ 2 ∂μ) / m / 4 := by ring
  linarith

omit [IsProbabilityMeasure μ] in
/-- **What to keep.** The choice that keeps exactly the contexts with `L ≤ T`. The part that is kept
and the part that is given up make up the cut mean. -/
theorem exists_keep (hobs : Measurable obs) (hℓ : Measurable ℓ) (hL : IsRatio μ ν (ℓ ∘ obs))
    (T0 : 0 < T) :
    ∃ ρ : O → ℝ, Measurable ρ ∧ (∀ o, ρ o ∈ Icc (0 : ℝ) 1) ∧ (∀ o, ℓ o = ∞ → ρ o = 0) ∧
      (∀ o, (ℓ o).toReal * ρ o ∈ Icc 0 T) ∧
      cutMean ν (ℓ ∘ obs) T = ∫ v, (ℓ (obs v)).toReal * ρ (obs v) ∂ν +
        T * ∫ v, (1 - ρ (obs v)) ∂ν ∧
      ∫ v, ((ℓ (obs v)).toReal * ρ (obs v)) ^ 2 ∂μ = ∫ v, (ℓ (obs v)).toReal * ρ (obs v) ∂ν := by
  classical
  have hset : MeasurableSet {o | ℓ o ≤ ENNReal.ofReal T} := hℓ measurableSet_Iic
  set ρ : O → ℝ := fun o => if ℓ o ≤ ENNReal.ofReal T then 1 else 0 with hρdef
  have hρ : Measurable ρ := Measurable.ite hset measurable_const measurable_const
  have h01 (o) : ρ o ∈ Icc (0 : ℝ) 1 := by
    simp only [hρdef]; split_ifs <;> simp
  have htop (o) (ho : ℓ o = ∞) : ρ o = 0 := by simp [hρdef, ho]
  -- the kept part and the part that is given up make up the cut ratio
  have split (o) : cut (ℓ o) T = (ℓ o).toReal * ρ o + T * (1 - ρ o) := by
    simp only [hρdef]
    split_ifs with h
    · rw [cut, min_eq_left h]; ring
    · rw [cut, min_eq_right (not_le.1 h).le, ENNReal.toReal_ofReal T0.le]; ring
  have hT (o) : (ℓ o).toReal * ρ o ∈ Icc 0 T := by
    refine ⟨mul_nonneg ENNReal.toReal_nonneg (h01 o).1, ?_⟩
    have h1 := cut_le (ℓ o) T0.le
    have h2 : 0 ≤ T * (1 - ρ o) := mul_nonneg T0.le (by linarith [(h01 o).2])
    linarith [split o]
  have hρo : Measurable fun v => ρ (obs v) := hρ.comp hobs
  have i1 : Integrable (fun v => (ℓ (obs v)).toReal * ρ (obs v)) ν :=
    integrable_of_mem_Icc ((hℓ.comp hobs).ennreal_toReal.mul hρo) fun v => hT (obs v)
  have i2 : Integrable (fun v => 1 - ρ (obs v)) ν :=
    integrable_of_mem_Icc (a := 0) (b := 1) (measurable_const.sub hρo) fun v =>
      ⟨by linarith [(h01 (obs v)).2], by linarith [(h01 (obs v)).1]⟩
  refine ⟨ρ, hρ, h01, htop, hT, ?_, ?_⟩
  · rw [cutMean_eq, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    exact integral_congr_ae (.of_forall fun v => split (obs v))
  · rw [hL.integral (f := fun v => (ℓ (obs v)).toReal * ρ (obs v)) fun v hv => by
      simp [htop _ hv]]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have : ρ (obs v) ^ 2 = ρ (obs v) := by simp only [hρdef]; split_ifs <;> simp
    simp only [Function.comp_apply]
    rw [mul_pow, this]; ring

/-- **The simple bound.** If `m e² = E* min(L, m e)`, then the least error from `m` records is at
most `e / 2`. The method keeps exactly the contexts with `L ≤ m e`. -/
theorem leastError_le_scale (hobs : Measurable obs) (hℓ : Measurable ℓ)
    (hL : IsRatio μ ν (ℓ ∘ obs)) {m : ℕ} (hm : 0 < m) {e : ℝ} (e0 : 0 < e)
    (he : m * e ^ 2 = cutMean ν (ℓ ∘ obs) (m * e)) :
    leastError μ ν obs m ≤ ENNReal.ofReal (e / 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have T0 : 0 < m * e := by positivity
  obtain ⟨ρ, hρ, h01, htop, hT, sum, second⟩ := exists_keep hobs hℓ hL T0
  set A := ∫ v, (1 - ρ (obs v)) ∂ν with hA
  set B := ∫ v, (ℓ (obs v)).toReal * ρ (obs v) ∂ν with hB
  have A0 : 0 ≤ A := integral_nonneg fun v => by
    change (0 : ℝ) ≤ 1 - ρ (obs v)
    linarith [(h01 (obs v)).2]
  have B0 : 0 ≤ B := integral_nonneg fun v => (hT (obs v)).1
  rw [← he] at sum
  have Ae : A ≤ e := by
    have : m * e * A ≤ m * e * e := by nlinarith
    exact le_of_mul_le_mul_left this T0
  refine minimaxError_le
    (Kernel.deterministic (keepMethod ℓ ρ) (measurable_keepMethod hℓ hρ m)) (by positivity) ?_
  rintro _ ⟨κ, hκ, rfl⟩
  refine (squaredError_keepMethod_le hobs hℓ hL hρ h01 htop hT κ hm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [← hA, second]
  have hB' : B / m = e ^ 2 - e * A := by
    rw [div_eq_iff hm'.ne']; linarith
  rw [hB']
  nlinarith

end Bounds

end BestPolicyValue.Causal.LogValue
