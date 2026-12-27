module

public import BestPolicyValue.Causal.LogValue.CoinRules
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # No method is much better: two rules that look alike

* `two_point_floor`: for two laws with densities `p` and `q`, every answer has a squared error of
  at least `(θ - θ')² ρ² / 2` in total, where `ρ` is a lower bound for the mean of `√(p q)`.
* `reachG_le_leastError`: the least error from `m` records is at least `G(1/m) / 4`. The two rules
  are coins with the probabilities `1/2 ± u / √8` of a `1`.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]

/-! ### Two laws -/

theorem two_point_pointwise {a b p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ^ 2 ≤ p * q)
    (c : ℝ) : (a - b) ^ 2 * (c * r - c ^ 2 * (p + q) / 4) ≤ p * a ^ 2 + q * b ^ 2 := by
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    have hr0 : r = 0 := by
      have : r ^ 2 ≤ 0 := by simpa [hp0] using hr
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    simp [hp0, hq0, hr0]
  · have h1 : r ^ 2 * (a - b) ^ 2 ≤ p * q * (a - b) ^ 2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    have h2 : (p + q) * (c * r - c ^ 2 * (p + q) / 4) ≤ r ^ 2 := by
      nlinarith [sq_nonneg (r - c * (p + q) / 2)]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (a - b))
    refine le_of_mul_le_mul_right (a := p + q) ?_ h
    nlinarith [sq_nonneg (p * a + q * b)]

/-- **Two laws that overlap.** Let `p` and `q` be densities, and let `r² ≤ p q`. Then the mean
squared errors of an answer `f` for `θ` under `p` and for `θ'` under `q` have at least the sum
`(θ - θ')² ρ² / 2`, where `ρ` is the mean of `r`. -/
theorem two_point_floor {Q : Measure X} {p q r f : X → ℝ} (hp : Integrable p Q)
    (hq : Integrable q Q) (hr : Integrable r Q) (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ x, 0 ≤ q x)
    (hpq : ∀ x, r x ^ 2 ≤ p x * q x) (p1 : ∫ x, p x ∂Q = 1) (q1 : ∫ x, q x ∂Q = 1) (θ θ' : ℝ)
    (h1 : Integrable (fun x => p x * (f x - θ) ^ 2) Q)
    (h2 : Integrable (fun x => q x * (f x - θ') ^ 2) Q) :
    (θ - θ') ^ 2 * (∫ x, r x ∂Q) ^ 2 / 2 ≤
      ∫ x, p x * (f x - θ) ^ 2 ∂Q + ∫ x, q x * (f x - θ') ^ 2 ∂Q := by
  set c := ∫ x, r x ∂Q with hc
  rw [← integral_add h1 h2]
  have i1 : Integrable (fun x => p x + q x) Q := hp.add hq
  have i2 : Integrable (fun x => c * r x) Q := hr.const_mul c
  have i3 : Integrable (fun x => c ^ 2 * (p x + q x) / 4) Q := (i1.const_mul _).div_const 4
  have i4 : Integrable (fun x => (θ - θ') ^ 2 * (c * r x - c ^ 2 * (p x + q x) / 4)) Q :=
    (i2.sub i3).const_mul _
  have key := integral_mono i4 (h1.add h2) fun x => by
    have := two_point_pointwise (a := f x - θ) (b := f x - θ') (p0 x) (q0 x) (hpq x) c
    rw [show f x - θ - (f x - θ') = -(θ - θ') by ring, neg_sq] at this
    exact this
  refine le_trans (le_of_eq ?_) key
  rw [integral_const_mul, integral_sub i2 i3, integral_const_mul, integral_div,
    integral_const_mul, integral_add hp hq, p1, q1, ← hc]
  ring

/-! ### Lower bounds for the least error -/

theorem lintegral_sq_sub {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f)
    (f01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫⁻ x, ENNReal.ofReal ((f x - θ) ^ 2) ∂P = ENNReal.ofReal (∫ x, (f x - θ) ^ 2 ∂P) := by
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun x => sq_nonneg _)).symm
  refine integrable_of_mem_Icc (a := 0) (b := 1) ((hf.sub_const θ).pow_const 2) fun x =>
    ⟨sq_nonneg _, ?_⟩
  have h1 := f01 x
  nlinarith [h1.1, h1.2, hθ.1, hθ.2]

section LeastError

variable {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}

/-- A lower bound for the least error of a list of cases follows if every method without a random
draw, with answers between `0` and `1`, has a large mean squared error in some case. -/
theorem le_minimaxError_of_sq {S : Set (Measure X × ℝ)}
    (hS : ∀ p ∈ S, IsProbabilityMeasure p.1 ∧ p.2 ∈ Icc (0 : ℝ) 1) {a : ℝ} (a0 : 0 ≤ a)
    (h : ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∃ p ∈ S, a ^ 2 ≤ ∫ x, (f x - p.2) ^ 2 ∂p.1) :
    ENNReal.ofReal a ≤ minimaxError S := by
  refine le_minimaxError (fun p hp => (hS p hp).2) fun f hf f01 => ?_
  obtain ⟨p, hp, hle⟩ := h f hf f01
  have := (hS p hp).1
  refine ⟨p, hp, ?_⟩
  rw [lintegral_sq_sub hf f01 (hS p hp).2, ← ofReal_sq_rpow a0]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)

/-- A lower bound for the least error follows if every method without a random draw, with answers
between `0` and `1`, has a large mean squared error for some rule. -/
theorem le_leastError_id {a : ℝ} (a0 : 0 ≤ a)
    (h : ∀ f : (Fin m → Ω × I) → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∃ κ : Kernel Ω I, IsMarkovKernel κ ∧
        a ^ 2 ≤ ∫ x, (f x - planValue ν κ) ^ 2 ∂logLaw μ id κ m) :
    ENNReal.ofReal a ≤ leastError μ ν id m := by
  refine le_minimaxError_of_sq ?_ a0 fun f hf f01 => ?_
  · rintro _ ⟨κ, hκ, rfl⟩
    exact ⟨inferInstanceAs (IsProbabilityMeasure (logLaw μ id κ m)), planValue_mem κ⟩
  · obtain ⟨κ, hκ, hle⟩ := h f hf f01
    exact ⟨_, ⟨κ, hκ, rfl⟩, hle⟩

/-- For `0 ≤ z ≤ 1` the root of `1 - z / 2` lies above the chord `1 - (1 - 1/√2) z`. -/
theorem sq_chord_le {k z : ℝ} (hk : k ^ 2 = 1 / 2) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    (1 - (1 - k) * z) ^ 2 ≤ 1 - z / 2 := by
  have h : 1 - z / 2 - (1 - (1 - k) * z) ^ 2 = (1 - k) ^ 2 * (z * (1 - z)) := by
    linear_combination (-z) * hk
  nlinarith [mul_nonneg (sq_nonneg (1 - k)) (mul_nonneg z0 (sub_nonneg.2 z1))]

/-- Every admissible function for `G(1/m)` gives a lower bound for the least error. -/
theorem quarter_le_leastError (hm : 0 < m) {u : Ω → ℝ} (hu : Measurable u)
    (u01 : ∀ v, u v ∈ Icc (0 : ℝ) 1) (hu2 : ∫ v, u v ^ 2 ∂μ ≤ 1 / m) :
    ENNReal.ofReal ((∫ v, u v ∂ν) / 4) ≤ leastError μ ν id m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set U := ∫ v, u v ∂ν with hU
  have U0 : 0 ≤ U := integral_nonneg fun v => (u01 v).1
  -- the numbers `k = 1 / √2` and `1 - k`
  set k : ℝ := Real.sqrt (1 / 2) with hkdef
  have hk2 : k ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have k0 : 0 < k := Real.sqrt_pos.2 (by norm_num)
  have k1 : k ≤ 1 := by nlinarith
  -- the two rules
  set h : Ω → ℝ := fun v => k * u v with hh
  set h' : Ω → ℝ := fun v => -(k * u v) with hh'
  have hm1 : Measurable h := hu.const_mul k
  have hm2 : Measurable h' := (hu.const_mul k).neg
  have b1 (v) : |h v| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg k0.le (u01 v).1)]
    exact unit_mul_le k1 (u01 v).1 (u01 v).2
  have b2 (v) : |h' v| ≤ 1 := by rw [hh', abs_neg]; exact b1 v
  have θ1 : planValue ν (coinRule h) = 1 / 2 + k * U / 2 := by
    rw [planValue_coinRule hm1 b1, hh, integral_const_mul]
  have θ2 : planValue ν (coinRule h') = 1 / 2 - k * U / 2 := by
    rw [planValue_coinRule hm2 b2, hh', integral_neg, integral_const_mul]; ring
  -- the overlap
  set g : Ω × I → ℝ := fun r => 1 - (1 - k) * u r.1 ^ 2 with hg
  have gm : Measurable g :=
    measurable_const.sub (((hu.comp measurable_fst).pow_const 2).const_mul (1 - k))
  have u2 (v) : u v ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ (u01 v).1 (u01 v).2⟩
  have g01 (r : Ω × I) : g r ∈ Icc (0 : ℝ) 1 := by
    have := u2 r.1
    constructor <;> simp only [hg] <;> nlinarith [this.1, this.2]
  have gC (r : Ω × I) : |g r| ≤ 1 := by
    rw [abs_of_nonneg (g01 r).1]; exact (g01 r).2
  have over (x : Fin m → Ω × I) : (∏ i, g (x i)) ^ 2 ≤ coinTilt h x * coinTilt h' x := by
    rw [← Finset.prod_pow, coinTilt, coinTilt, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
    have h1 := sq_chord_le hk2 (u2 (x i).1).1 (u2 (x i).1).2
    have h2 := side_sq_le (x i).2
    have h3 : (1 + h (x i).1 * side (x i).2) * (1 + h' (x i).1 * side (x i).2) =
        1 - u (x i).1 ^ 2 / 2 * side (x i).2 ^ 2 := by
      simp only [hh, hh']
      linear_combination (-(u (x i).1 ^ 2 * side (x i).2 ^ 2)) * hk2
    rw [h3]
    refine h1.trans ?_
    nlinarith [(u2 (x i).1).1]
  have ρ : k ≤ ∫ x, ∏ i, g (x i) ∂coinLog μ m := by
    rw [integral_coinLog_prod gm gC]
    have e : ∫ v, (g (v, 0) + g (v, 1)) / 2 ∂μ = 1 - (1 - k) * ∫ v, u v ^ 2 ∂μ := by
      simp only [hg]
      simp_rw [add_self_div_two]
      rw [integral_sub (integrable_const _)
        ((integrable_of_mem_Icc (hu.pow_const 2) u2).const_mul _), integral_const_mul]
      simp
    rw [e]
    set E := ∫ v, u v ^ 2 ∂μ with hE
    have E0 : 0 ≤ E := integral_nonneg fun v => (u2 v).1
    have E1 : E ≤ 1 := by
      have : (1 : ℝ) / m ≤ 1 := by
        rw [div_le_one hm']; exact_mod_cast hm
      linarith
    have bern := one_add_mul_le_pow (a := -((1 - k) * E)) (by nlinarith) m
    have hmE : m * E ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu2 hm'.le
      rwa [mul_one_div_cancel hm'.ne'] at this
    have : 1 + -((1 - k) * E) = 1 - (1 - k) * E := by ring
    rw [this] at bern
    refine le_trans ?_ bern
    nlinarith
  refine le_leastError_id (by positivity) fun f hf f01 => ?_
  have K1 := isMarkovKernel_coinRule hm1 b1
  have K2 := isMarkovKernel_coinRule hm2 b2
  have fb {t : Ω → ℝ} (ht : Measurable t) (t1 : ∀ v, |t v| ≤ 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
      Integrable (fun x => coinTilt t x * (f x - θ) ^ 2) (coinLog μ m) := by
    refine integrable_of_mem_Icc (a := 0) (b := 2 ^ m)
      ((measurable_coinTilt ht m).mul ((hf.sub_const θ).pow_const 2)) fun x => ?_
    have h1 := coinTilt_nonneg t1 x
    have h2 := coinTilt_le t1 x
    have h3 : (f x - θ) ^ 2 ≤ 1 := by nlinarith [(f01 x).1, (f01 x).2, hθ.1, hθ.2]
    exact ⟨mul_nonneg h1 (sq_nonneg _), by nlinarith [sq_nonneg (f x - θ)]⟩
  have key := two_point_floor (f := f) (integrable_coinTilt (μ := μ) hm1 b1 m)
    (integrable_coinTilt hm2 b2 m)
    (integrable_of_mem_Icc (a := 0) (b := 1)
      (Finset.measurable_prod _ fun i _ => gm.comp (measurable_pi_apply i)) fun x =>
        ⟨Finset.prod_nonneg fun i _ => (g01 (x i)).1,
          Finset.prod_le_one₀ (fun i _ => (g01 (x i)).1) fun i _ => (g01 (x i)).2⟩)
    (coinTilt_nonneg b1) (coinTilt_nonneg b2) over
    (integral_coinTilt hm1 b1 m) (integral_coinTilt hm2 b2 m)
    (planValue ν (coinRule h)) (planValue ν (coinRule h'))
    (fb hm1 b1 (planValue_mem _)) (fb hm2 b2 (planValue_mem _))
  rw [← integral_logLaw_coinRule hm1 b1 m fun x => (f x - planValue ν (coinRule h)) ^ 2,
    ← integral_logLaw_coinRule hm2 b2 m fun x => (f x - planValue ν (coinRule h')) ^ 2] at key
  have low : U ^ 2 / 8 ≤ (planValue ν (coinRule h) - planValue ν (coinRule h')) ^ 2 *
      (∫ x, ∏ i, g (x i) ∂coinLog μ m) ^ 2 / 2 := by
    rw [θ1, θ2, show 1 / 2 + k * U / 2 - (1 / 2 - k * U / 2) = k * U by ring, mul_pow, hk2]
    have : k ^ 2 ≤ (∫ x, ∏ i, g (x i) ∂coinLog μ m) ^ 2 := pow_le_pow_left₀ k0.le ρ 2
    rw [hk2] at this
    nlinarith [sq_nonneg U]
  have key' := low.trans key
  by_cases c : (U / 4) ^ 2 ≤ ∫ x, (f x - planValue ν (coinRule h)) ^ 2 ∂logLaw μ id (coinRule h) m
  · exact ⟨_, K1, c⟩
  · refine ⟨_, K2, ?_⟩
    rw [not_le] at c
    nlinarith

/-- **No method is much better.** The least error from `m` records is at least `G(1/m) / 4`,
whatever part of the context is recorded. -/
theorem reachG_le_leastError {obs : Ω → O} (hobs : Measurable obs) (hm : 0 < m) :
    ENNReal.ofReal (reachG μ ν (1 / m) / 4) ≤ leastError μ ν obs m := by
  refine le_trans ?_ (leastError_id_le μ ν hobs m)
  by_cases htop : leastError μ ν id m = ∞
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop, div_le_iff₀ (by norm_num)]
    refine reachG_le (by positivity) fun u hu u01 hu2 => ?_
    have := (ENNReal.ofReal_le_iff_le_toReal htop).1 (quarter_le_leastError (ν := ν) hm hu u01 hu2)
    linarith

end LeastError

end BestPolicyValue.Causal.LogValue
