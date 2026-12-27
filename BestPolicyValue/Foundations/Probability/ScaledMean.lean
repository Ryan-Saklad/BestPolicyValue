module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-! # Exponential moments of a rescaled sample mean

A bounded nonnegative score with expectation at most 1/c has second
moment at most 1/c. For the mean multiplied by c, this saves one power
of c in the Chernoff bound. Here the score can have an arbitrary law on
[0,1] and the estimate holds for both signs of the tilt.
-/

noncomputable section

namespace BestPolicyValue.Foundations.Probability

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ}

/-- A unit-interval score has an exponential moment controlled by its mean. -/
theorem integral_exp_unitScore_le (hf : Measurable f) (hb : ∀ r, f r ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (ht : |t| ≤ 1) :
    ∫ r, Real.exp (t * f r) ∂P ≤ Real.exp ((t + t ^ 2) * ∫ r, f r ∂P) := by
  have small (r) : |t * f r| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hb r).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb r).2).trans ht
  have hi : Integrable f P :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (.of_forall hb)
  have he : Integrable (fun r => Real.exp (t * f r)) P :=
    Integrable.of_mem_Icc 0 (Real.exp 1) ((hf.const_mul t).exp).aemeasurable
      (.of_forall fun r =>
        ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_abs_self _).trans (small r))⟩)
  have bound (r) : Real.exp (t * f r) ≤ 1 + (t + t ^ 2) * f r := by
    have hsq : f r ^ 2 ≤ f r := by
      rw [sq]
      exact mul_le_of_le_one_right (hb r).1 (hb r).2
    have hx := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (small r))
    rw [mul_pow] at hx
    linarith only [hx, mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  calc
    _ ≤ ∫ r, 1 + (t + t ^ 2) * f r ∂P :=
      integral_mono he ((integrable_const 1).add (hi.const_mul _)) bound
    _ = 1 + (t + t ^ 2) * ∫ r, f r ∂P := by
      rw [integral_add (integrable_const 1) (hi.const_mul _), integral_const_mul]
      simp
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

/-- A mean scaled by c has log moment bounded by a²c/n when its
expectation V is at most one and |a|c ≤ n. -/
theorem integral_exp_scaledMean_le (hf : Measurable f) (hb : ∀ r, f r ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {c V a : ℝ} (hc : 0 < c) (hV : V ≤ 1)
    (hmean : ∫ r, f r ∂P = V / c) (ha : |a| * c ≤ n) :
    ∫ x : Fin n → Ω, Real.exp (a * (c / n * (∑ i, f (x i)) - V))
      ∂Measure.pi (fun _ => P) ≤ Real.exp (a ^ 2 * c / n) := by
  let t := a * (c / n)
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : |t| ≤ 1 := by
    rw [show t = a * c / n by dsimp [t]; ring, abs_div, abs_mul,
      abs_of_pos hc, abs_of_pos npos]
    exact (div_le_one npos).mpr ha
  have factor (x : Fin n → Ω) :
      Real.exp (a * (c / n * (∑ i, f (x i)) - V)) =
        Real.exp (-a * V) * ∏ i, Real.exp (t * f (x i)) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    dsimp only [t]
    ring
  have hsingle := integral_exp_unitScore_le (P := P) hf hb t ht
  rw [hmean] at hsingle
  simp_rw [factor]
  rw [integral_const_mul, integral_fintype_prod_eq_pow
    (fun r => Real.exp (t * f r)), Fintype.card_fin]
  calc
    _ ≤ Real.exp (-a * V) * Real.exp ((t + t ^ 2) * (V / c)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg fun _ => (Real.exp_pos _).le) hsingle n) (Real.exp_pos _).le
    _ = Real.exp (a ^ 2 * c / n * V) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp only [t]
      field_simp
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hV)

/-- An elementary way to pass from a shifted exponential moment to a
second moment without integrating a tail bound. -/
theorem sq_le_shifted_exp {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (b : ℝ) :
    h ^ 2 ≤ 2 * b ^ 2 + 8 / a ^ 2 * (Real.exp (-a * b) * Real.exp (a * h)) := by
  let v := 2 / a * Real.exp (a / 2 * (h - b))
  have hv : h ≤ b + v := by
    dsimp only [v]
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a / 2 * (h - b))]
  have hv2 : 2 * v ^ 2 = 8 / a ^ 2 * (Real.exp (-a * b) * Real.exp (a * h)) := by
    dsimp only [v]
    rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    rw [show (2 : ℝ) * (a / 2 * (h - b)) = -a * b + a * h by ring]
    ring
  rw [← hv2]
  exact (pow_le_pow_left₀ hh hv 2).trans (by nlinarith only [sq_nonneg (b - v)])

/-- The exponential error of a clipped empirical maximum is witnessed
by a single empirical or population maximizer. The index works for all
nonnegative tilts, allowing a different tilt for each coordinate. -/
theorem exists_exp_clipped_max_le {ι : Type*} [Finite ι] [Nonempty ι]
    (S V : ι → ℝ) (hV : (⨆ i, V i) ≤ 1) :
    ∃ z, ∀ a : ℝ, 0 ≤ a →
      Real.exp (a * |min 1 (⨆ i, S i) - ⨆ i, V i|) ≤
        Real.exp (a * (S z - V z)) + Real.exp (-a * (S z - V z)) := by
  by_cases h : (⨆ i, V i) ≤ min 1 (⨆ i, S i)
  · obtain ⟨z, hz⟩ := exists_eq_ciSup_of_finite (f := S)
    have hs : min 1 (⨆ i, S i) ≤ S z := by rw [hz]; exact min_le_right _ _
    have hv : V z ≤ ⨆ i, V i := le_ciSup (Set.finite_range V).bddAbove z
    refine ⟨z, fun a ha => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub hs hv) ha)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · obtain ⟨z, hz⟩ := exists_eq_ciSup_of_finite (f := V)
    have hs : S z ≤ min 1 (⨆ i, S i) := by
      have hlt : min 1 (⨆ i, S i) < 1 := (lt_of_not_ge h).trans_le hV
      have hsup : (⨆ i, S i) ≤ 1 := by
        by_contra! hl
        exact (ne_of_lt hlt) (min_eq_left hl.le)
      rw [min_eq_right hsup]
      exact le_ciSup (Set.finite_range S).bddAbove z
    refine ⟨z, fun a ha => ?_⟩
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), ← neg_mul_eq_mul_neg, ← neg_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (sub_le_sub hs hz.ge) (neg_nonpos.mpr ha)

end BestPolicyValue.Foundations.Probability
