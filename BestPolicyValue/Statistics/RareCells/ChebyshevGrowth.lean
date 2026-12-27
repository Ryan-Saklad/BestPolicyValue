module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

@[expose] public section

/-! # How fast a bounded polynomial can grow outside its interval

A polynomial of degree at most `n` that is bounded by one on an interval is at most as large outside
as the Chebyshev polynomial of degree `n`, and so are its Taylor coefficients there.
-/

namespace BestPolicyValue.Statistics.RareCells

open Polynomial Polynomial.Chebyshev Real

/-- Above one the Chebyshev polynomial grows at most like `exp (n * √(2 * u))`. -/
theorem eval_T_one_add_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (T ℝ n).eval (1 + u) ≤ exp (n * √(2 * u)) := by
  have h1 : (1 : ℝ) ≤ 1 + u := by linarith
  have hcosh : 1 + u ≤ cosh (√(2 * u)) := by
    have h : √(2 * u) / 2 ≤ sinh (√(2 * u) / 2) := self_le_sinh_iff.2 (by positivity)
    have h2 : (√(2 * u) / 2) ^ 2 ≤ sinh (√(2 * u) / 2) ^ 2 := by gcongr
    rw [div_pow, sq_sqrt (by positivity)] at h2
    have h3 := cosh_two_mul (√(2 * u) / 2)
    rw [cosh_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h3
    linarith
  have harc : arcosh (1 + u) ≤ √(2 * u) := by
    rw [← abs_of_nonneg (arcosh_nonneg h1), ← abs_of_nonneg (sqrt_nonneg (2 * u)),
      ← cosh_le_cosh, cosh_arcosh h1]
    exact hcosh
  have h0 := arcosh_nonneg h1
  rw [← cosh_arcosh h1, T_real_cosh, cosh_eq]
  have : exp (-((n : ℤ) * arcosh (1 + u))) ≤ exp ((n : ℤ) * arcosh (1 + u)) := by
    apply exp_le_exp.2
    have : 0 ≤ ((n : ℤ) : ℝ) * arcosh (1 + u) := by positivity
    linarith
  calc _ ≤ exp ((n : ℤ) * arcosh (1 + u)) := by linarith
    _ ≤ _ := by
      apply exp_le_exp.2
      push_cast
      gcongr

/-- Above one the Chebyshev polynomial of degree `n` is at most `(2 * y) ^ n`. -/
theorem eval_T_le_pow (n : ℕ) {y : ℝ} (hy : 1 ≤ y) : (T ℝ n).eval y ≤ (2 * y) ^ n := by
  have h0 := arcosh_nonneg hy
  have hexp : exp (arcosh y) ≤ 2 * y := by
    conv_rhs => rw [← cosh_arcosh hy, cosh_eq]
    linarith [exp_pos (-arcosh y)]
  conv_lhs => rw [← cosh_arcosh hy, T_real_cosh, cosh_eq]
  have : exp (-((n : ℤ) * arcosh y)) ≤ exp ((n : ℤ) * arcosh y) := by
    apply exp_le_exp.2
    have : 0 ≤ ((n : ℤ) : ℝ) * arcosh y := by positivity
    linarith
  calc _ ≤ exp ((n : ℤ) * arcosh y) := by linarith
    _ = exp (arcosh y) ^ n := by rw [← exp_nat_mul]; push_cast; rfl
    _ ≤ _ := by gcongr

/-- A polynomial that is bounded by `ε` on `[-1, 1]` has, at a point at or above one, Taylor
coefficients at most `ε` times those of the Chebyshev polynomial. -/
theorem abs_coeff_taylor_le {n : ℕ} {Q : ℝ[X]} {ε : ℝ} (hε : 0 < ε) (deg : Q.degree ≤ n)
    (bound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ ε) {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    |(taylor y Q).coeff k| ≤ ε * (taylor y (T ℝ n)).coeff k := by
  have key (σ : ℝ) (hσ : |σ| = 1) :
      σ * (taylor y Q).coeff k ≤ ε * (taylor y (T ℝ n)).coeff k := by
    have h := eval_iterate_derivative_le_of_forall_abs_le_one (P := C (σ / ε) * Q) (k := k) hy
      (by rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans deg) (fun x hx => by
        rw [eval_mul, eval_C, abs_mul, abs_div, hσ, abs_of_pos hε, one_div,
          inv_mul_le_iff₀ hε, mul_one]
        exact bound x hx)
    have fac (R : ℝ[X]) : (derivative^[k] R).eval y = k.factorial * (taylor y R).coeff k := by
      rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
    rw [fac, fac] at h
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h := le_of_mul_le_mul_left h hk
    rw [← smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      div_mul_eq_mul_div,
      div_le_iff₀ hε] at h
    linarith
  rw [abs_le]
  constructor
  · have := key (-1) (by simp)
    linarith
  · simpa using key 1 (by simp)

/-- The Taylor coefficients of the Chebyshev polynomial at a point at or above one are not
negative. -/
theorem coeff_taylor_T_nonneg (n : ℕ) {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    0 ≤ (taylor y (T ℝ n)).coeff k := by
  have := abs_coeff_taylor_le (n := n) (Q := 0) one_pos (by simp) (by simp) hy k
  simpa using this

/-- **Growth above the unit interval.** A polynomial of degree at most `n` that is bounded by one on
`[0, 1]` is at most `(4 * x) ^ n` for `x ≥ 1`. -/
theorem abs_eval_le_pow_of_bounded {n : ℕ} {P : ℝ[X]} (deg : P.natDegree ≤ n)
    (bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    |P.eval x| ≤ (4 * x) ^ n := by
  let Q : ℝ[X] := P.comp (C (1 / 2) * X + C (1 / 2))
  have hQ (y : ℝ) : Q.eval y = P.eval ((y + 1) / 2) := by
    simp only [Q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  have hdeg : Q.degree ≤ n := by
    refine degree_le_of_natDegree_le (natDegree_comp_le.trans ?_)
    calc P.natDegree * _ ≤ n * 1 := Nat.mul_le_mul deg natDegree_linear_le
      _ = n := mul_one n
  have h := abs_coeff_taylor_le one_pos hdeg (fun y hy => by
    rw [hQ]
    exact bound _ ⟨by linarith [hy.1], by linarith [hy.2]⟩) (show (1 : ℝ) ≤ 2 * x - 1 by linarith) 0
  rw [taylor_coeff_zero, taylor_coeff_zero, one_mul, hQ,
    show (2 * x - 1 + 1) / 2 = x by ring] at h
  refine h.trans ((eval_T_le_pow n (by linarith)).trans ?_)
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

end BestPolicyValue.Statistics.RareCells
