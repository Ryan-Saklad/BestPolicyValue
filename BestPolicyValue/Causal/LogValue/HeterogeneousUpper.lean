module

public import BestPolicyValue.Causal.LogValue.HeterogeneousRow

@[expose] public section

/-! # Upper risk for the policy value under a shifted target population

The target proportion and logging mass of a context can differ arbitrarily.
Weighting the Cauchy--Schwarz inequality by the row radii preserves the
square of their target-weighted mean. The proof needs no independence
between different estimated rows.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

variable {d n : ℕ} {k : Fin d → ℕ} (μ : Measure (Σ x, Fin (k x)))
    (κ : Kernel (Σ x, Fin (k x)) I) {q : Fin d → ℝ}

theorem measurable_menuEstimate (q : Fin d → ℝ) :
    Measurable (menuEstimate (n := n) μ q) :=
  Finset.measurable_fun_sum _ fun x _ => (measurable_menuRowEstimate μ x).const_mul _

theorem measurable_midpointRowEstimate (x : Fin d) :
    Measurable (midpointRowEstimate (n := n) μ x) := by
  by_cases h : 6 * rowUpper μ n x ≤ 1 / 2
  · have he : midpointRowEstimate (n := n) μ x = menuRowEstimate μ x := by
      ext D
      rw [midpointRowEstimate, ite_eq_left h]
    rw [he]
    exact measurable_menuRowEstimate μ x
  · have he : midpointRowEstimate (n := n) μ x = fun _ => (1 : ℝ) / 2 := by
      ext D
      rw [midpointRowEstimate, ite_eq_right h]
    rw [he]
    exact measurable_const

theorem measurable_midpointMenuEstimate (q : Fin d → ℝ) :
    Measurable (midpointMenuEstimate (n := n) μ q) :=
  Finset.measurable_fun_sum _ fun x _ => (measurable_midpointRowEstimate μ x).const_mul _

/-- A weighted Cauchy--Schwarz inequality with the radius in the denominator.
It remains valid for target weights equal to zero. -/
theorem menuAggregate_sq_le (hq : IsProbVec q) (r : Fin d → ℝ) (hr : ∀ x, 0 < r x)
    (T : Fin d → ℝ) :
    ((∑ x, q x * T x) - menuValue q κ) ^ 2 ≤
      (∑ x, q x * r x) * ∑ x, q x / r x * (T x - menuRowValue κ x) ^ 2 := by
  let e := fun x => T x - menuRowValue κ x
  let w := fun x => Real.sqrt (q x * r x)
  let f := fun x => w x * e x / r x
  have hw (x) : w x ^ 2 = q x * r x :=
    Real.sq_sqrt (mul_nonneg (hq.nonneg x) (hr x).le)
  have hf (x) : f x ^ 2 = q x / r x * e x ^ 2 := by
    have hx := hr x
    dsimp only [f]
    rw [div_pow, mul_pow, hw x]
    field_simp
  have hprod (x) : w x * f x = q x * e x := by
    have hx := hr x
    dsimp only [f]
    rw [← mul_div_assoc, ← mul_assoc, ← sq, hw x]
    field_simp
  have aggregate : (∑ x, q x * T x) - menuValue q κ = ∑ x, q x * e x := by
    unfold menuValue
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => (mul_sub _ _ _).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w f
  simp_rw [hprod, hw, hf] at hcs
  rw [aggregate]
  exact hcs

/-- Rowwise squared error bounds imply a squared error bound using the
same weighted average as the target. There is no independence hypothesis
on the row estimates. -/
theorem menuAggregate_squaredError (hq : IsProbVec q) (r : Fin d → ℝ) (hr : ∀ x, 0 < r x)
    (T : Fin d → (Fin n → (Σ x, Fin (k x)) × I) → ℝ)
    (hm : Measurable (fun D => ∑ x, q x * T x D))
    (hi : ∀ x, Integrable (fun D => (T x D - menuRowValue κ x) ^ 2) (logLaw μ id κ n))
    (hs : ∀ x, ∫ D, (T x D - menuRowValue κ x) ^ 2 ∂logLaw μ id κ n ≤ r x ^ 2) :
    squaredError (logLaw μ id κ n)
      (Kernel.deterministic (fun D => ∑ x, q x * T x D) hm) (menuValue q κ) ≤
        ENNReal.ofReal ((∑ x, q x * r x) ^ 2) := by
  let R := ∑ x, q x * r x
  let P := logLaw μ id κ n
  let F := fun x (D : Fin n → (Σ x, Fin (k x)) × I) =>
    q x / r x * (T x D - menuRowValue κ x) ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hq.nonneg x) (hr x).le
  have hF (x) : Integrable (F x) P := (hi x).const_mul _
  have hP : Integrable (fun D => R * ∑ x, F x D) P :=
    (integrable_finsetSum _ fun x _ => hF x).const_mul _
  have hsq : Integrable (fun D => ((∑ x, q x * T x D) - menuValue q κ) ^ 2) P := by
    refine hP.mono' ((hm.sub_const _).pow_const 2).aestronglyMeasurable
      (.of_forall fun D => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact menuAggregate_sq_le κ hq r hr (fun x => T x D)
  have hterm (x) : ∫ D, F x D ∂P ≤ q x * r x := by
    have hx := hr x
    dsimp only [F]
    rw [integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (hs x) (div_nonneg (hq.nonneg x) hx.le)) ?_
    apply le_of_eq
    field_simp
  rw [squaredError_deterministic, ← ofReal_integral_eq_lintegral_ofReal hsq
    (.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ D, R * ∑ x, F x D ∂P :=
      integral_mono hsq hP fun D => menuAggregate_sq_le κ hq r hr (fun x => T x D)
    _ = R * ∑ x, ∫ D, F x D ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun x _ => hF x]
    _ ≤ R * ∑ x, q x * r x :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) hR
    _ = _ := (sq R).symm

variable [∀ x, NeZero (k x)] [IsProbabilityMeasure μ] [IsMarkovKernel κ]

/-- For the clipped maximum, each row contributes at most six times its
uncertainty, weighted by its target population. -/
theorem menuEstimate_squaredError (hn : 0 < n) (hq : IsProbVec q) :
    squaredError (logLaw μ id κ n)
      (Kernel.deterministic (menuEstimate μ q) (measurable_menuEstimate μ q)) (menuValue q κ) ≤
        ENNReal.ofReal (36 * (∑ x, q x * rowUpper μ n x) ^ 2) := by
  have hscale : 36 * (∑ x, q x * rowUpper μ n x) ^ 2 =
      (∑ x, q x * (6 * rowUpper μ n x)) ^ 2 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← mul_pow, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hscale]
  exact menuAggregate_squaredError μ κ hq (fun x => 6 * rowUpper μ n x)
    (fun x => mul_pos (by norm_num) (rowUpper_pos μ hn x))
    (menuRowEstimate μ) (measurable_menuEstimate μ q) (integrable_menuRow_sq μ κ)
      (fun x => by simpa only [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num] using
        integral_menuRow_sq_le μ κ hn x)

/-- For an unsupported or poorly sampled row, the midpoint estimate caps
the maximum risk at a quarter. -/
theorem midpointMenuEstimate_squaredError (hn : 0 < n) (hq : IsProbVec q) :
    squaredError (logLaw μ id κ n)
      (Kernel.deterministic (midpointMenuEstimate μ q) (measurable_midpointMenuEstimate μ q))
        (menuValue q κ) ≤ ENNReal.ofReal ((∑ x, q x * min (1 / 2) (6 * rowUpper μ n x)) ^ 2) := by
  refine menuAggregate_squaredError μ κ hq (fun x => min (1 / 2) (6 * rowUpper μ n x))
    (fun x => lt_min (by norm_num) (mul_pos (by norm_num) (rowUpper_pos μ hn x)))
    (midpointRowEstimate μ) (measurable_midpointMenuEstimate μ q) ?_ ?_
  · intro x
    by_cases h : 6 * rowUpper μ n x ≤ 1 / 2
    · simpa only [midpointRowEstimate, h, ite_true] using integrable_menuRow_sq (n := n) μ κ x
    · simp only [midpointRowEstimate, h, ite_false]
      exact integrable_const _
  · intro x
    by_cases h : 6 * rowUpper μ n x ≤ 1 / 2
    · simp only [midpointRowEstimate, h, ite_true, min_eq_right h, mul_pow,
        show (6 : ℝ) ^ 2 = 36 by norm_num]
      exact integral_menuRow_sq_le μ κ hn x
    · simp only [midpointRowEstimate, h, ite_false, min_eq_left (le_of_not_ge h),
        integral_const, probReal_univ, one_smul]
      have hv := menuRowValue_mem κ x
      nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
/-- The same deterministic method works for every Markov outcome kernel. -/
theorem heterogeneousUpper : HeterogeneousUpper := by
  intro d n k hk hn μ hμ q hq
  refine ⟨Kernel.deterministic (menuEstimate μ q) (measurable_menuEstimate μ q),
    inferInstance, fun _ => Kernel.deterministic_apply _ _, ?_⟩
  intro κ hκ
  exact menuEstimate_squaredError μ κ hn hq

/-- Using the midpoint where it gives the better bound yields a uniform
risk guarantee even with unobserved actions. -/
theorem midpointMenuUpper : MidpointMenuUpper := by
  intro d n k hk hn μ hμ q hq
  refine ⟨Kernel.deterministic (midpointMenuEstimate μ q) (measurable_midpointMenuEstimate μ q),
    inferInstance, fun _ => Kernel.deterministic_apply _ _, ?_⟩
  intro κ hκ
  exact midpointMenuEstimate_squaredError μ κ hn hq

end BestPolicyValue.Causal.LogValue
