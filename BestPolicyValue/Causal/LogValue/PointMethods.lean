module

public import BestPolicyValue.Causal.LogValue.Method
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

/-! # Lower bounds need only look at simple methods

* `exists_point_method`: for every method with a random draw of its own there is a method without
  one, with answers between `0` and `1`, whose mean squared error is never larger.
* `le_minimaxError`: so a bound for all methods of the second kind is a bound for the least error.
* `minimaxError_le_of_map`: a method that sees less has no smaller error.
* `leastError_id_le`: if less than the whole context is recorded, the least error does not go down.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

variable {Ω O X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace Y]

/-- The square of the mean of a bounded function is at most the mean of its square. -/
theorem sq_integral_le {P : Measure X} [IsProbabilityMeasure P] {g : X → ℝ} (hg : MemLp g 2 P) :
    (∫ x, g x ∂P) ^ 2 ≤ ∫ x, g x ^ 2 ∂P := by
  have h1 := variance_nonneg g P
  rw [variance_eq_sub hg] at h1
  simpa using h1

theorem memLp_two_of_bound {P : Measure X} [IsFiniteMeasure P] {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : MemLp g 2 P :=
  (memLp_top_of_bound hg.aestronglyMeasurable C
    (.of_forall fun x => by simpa using hC x)).mono_exponent le_top

/-- For every method there is a method without a random draw of its own, with answers between `0`
and `1`, that is at least as good for every number between `0` and `1`, whatever is seen. -/
theorem exists_point_method (T : Kernel X ℝ) [IsMarkovKernel T] :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, ∀ θ ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal ((f x - θ) ^ 2) ≤ ∫⁻ t, ENNReal.ofReal ((t - θ) ^ 2) ∂T x := by
  set g : ℝ → ℝ := fun t => max 0 (min t 1) with hg
  have gm : Measurable g := by fun_prop
  have g01 (t) : g t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  refine ⟨fun x => ∫ t, g t ∂T x, (gm.stronglyMeasurable.integral_kernel (κ := T)).measurable,
    fun x => ?_, fun x θ hθ => ?_⟩
  · have hi : Integrable g (T x) := Integrable.of_mem_Icc 0 1 gm.aemeasurable (.of_forall g01)
    refine ⟨integral_nonneg fun t => (g01 t).1, ?_⟩
    have := integral_mono hi (integrable_const 1) fun t => (g01 t).2
    simpa using this
  · have hi : Integrable g (T x) := Integrable.of_mem_Icc 0 1 gm.aemeasurable (.of_forall g01)
    have hb (t) : |g t - θ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(g01 t).1, (g01 t).2, hθ.1, hθ.2]
    have h2 : MemLp (fun t => g t - θ) 2 (T x) := memLp_two_of_bound (gm.sub_const θ) hb
    have h3 := sq_integral_le h2
    rw [integral_sub hi (integrable_const _)] at h3
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h3
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (.of_forall fun t => sq_nonneg _)]
    refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (g t - θ), ← sq_abs (t - θ)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simp only [hg]
    rcases le_total t 0 with h0 | h0
    · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0, abs_sub_comm, abs_sub_comm t,
        abs_of_nonneg (by linarith [hθ.1]), abs_of_nonneg (by linarith [hθ.1])]
      linarith
    · rcases le_total t 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right h0]
      · rw [min_eq_right h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith [hθ.2]),
          abs_of_nonneg (by linarith [hθ.2])]
        linarith

/-- **Simple methods are enough for a lower bound.** If every method without a random draw, with
answers between `0` and `1`, has the error `a` or more in some case, then the least error is at
least `a`. -/
theorem le_minimaxError {S : Set (Measure X × ℝ)} (hS : ∀ p ∈ S, p.2 ∈ Icc (0 : ℝ) 1) {a : ℝ≥0∞}
    (h : ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∃ p ∈ S, a ≤ (∫⁻ x, ENNReal.ofReal ((f x - p.2) ^ 2) ∂p.1) ^ (1 / 2 : ℝ)) :
    a ≤ minimaxError S := by
  refine le_iInf₂ fun T hT => ?_
  obtain ⟨f, hf, f01, hle⟩ := exists_point_method T
  obtain ⟨p, hp, ha⟩ := h f hf f01
  refine le_iSup₂_of_le p hp (ha.trans ?_)
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x => hle x p.2 (hS p hp)) (by norm_num)

/-- **A method that sees less has no smaller error.** -/
theorem minimaxError_le_of_map {S : Set (Measure X × ℝ)} {S' : Set (Measure Y × ℝ)} {φ : X → Y}
    (hφ : Measurable φ) (h : ∀ p ∈ S, (p.1.map φ, p.2) ∈ S') :
    minimaxError S ≤ minimaxError S' := by
  refine le_iInf₂ fun T hT => ?_
  refine iInf₂_le_of_le (T.comap φ hφ) inferInstance (iSup₂_le fun p hp => ?_)
  refine le_iSup₂_of_le (p.1.map φ, p.2) (h p hp) (le_of_eq ?_)
  congr 1
  simp only [squaredError]
  rw [lintegral_map _ hφ]
  · rfl
  · exact Measurable.lintegral_kernel (by fun_prop)

theorem minimaxError_mono {S S' : Set (Measure X × ℝ)} (h : S ⊆ S') :
    minimaxError S ≤ minimaxError S' :=
  iInf₂_mono fun _ _ => biSup_mono fun _ hp => h hp

theorem recordLaw_eq_map (μ : Measure Ω) (obs : Ω → O) (κ : Kernel Ω I) :
    recordLaw μ obs κ = (recordLaw μ id κ).map (Prod.map obs id) := by
  simp [recordLaw]

/-- The law of the records with less than the whole context is an image of the law with all of
it. -/
theorem logLaw_eq_map (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O} (hobs : Measurable obs)
    (κ : Kernel Ω I) [IsMarkovKernel κ] (m : ℕ) :
    logLaw μ obs κ m = (logLaw μ id κ m).map fun x i => Prod.map obs id (x i) := by
  unfold logLaw
  rw [recordLaw_eq_map μ obs κ, Measure.pi_map_pi
    (f := fun _ : Fin m => (Prod.map obs id : Ω × I → O × I))
    fun _ => (hobs.prodMap measurable_id).aemeasurable]

/-- If less than the whole context is recorded, the least error does not go down. -/
theorem leastError_id_le (μ ν : Measure Ω) [IsProbabilityMeasure μ] {obs : Ω → O}
    (hobs : Measurable obs) (m : ℕ) : leastError μ ν id m ≤ leastError μ ν obs m := by
  refine minimaxError_le_of_map (φ := fun x i => Prod.map obs id (x i)) ?_ ?_
  · exact .of_eval fun i =>
      (hobs.prodMap measurable_id).comp (measurable_pi_apply i)
  · rintro _ ⟨κ, hκ, rfl⟩
    exact ⟨κ, hκ, by rw [logLaw_eq_map μ hobs κ m]⟩

end BestPolicyValue.Causal.LogValue
