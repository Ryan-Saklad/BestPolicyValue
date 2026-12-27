module

public import BestPolicyValue.Causal.LogValue.HeterogeneousUpperStatement
public import BestPolicyValue.Causal.LogValue.Method
public import BestPolicyValue.Foundations.Probability.ScaledMean

@[expose] public section

/-! # Inverse probability estimates with heterogeneous logging probabilities

The classical Hansen--Hurwitz inverse probability estimator for sampling
with replacement uses the reciprocal cell probability. A centered cell
estimate has log moment at most a²/(np), where p is the cell probability.
Rows with missing cells will use the deterministic range bound.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open BestPolicyValue.Foundations.Probability (integral_exp_scaledMean_le)
open scoped ENNReal unitInterval

variable {d n : ℕ} {k : Fin d → ℕ}

theorem measurable_menuReward (c : Σ x, Fin (k x)) : Measurable (menuReward c) :=
  Measurable.ite ((measurableSet_singleton c).preimage measurable_fst)
    (measurable_subtype_coe.comp measurable_snd) measurable_const

theorem menuReward_mem (c : Σ x, Fin (k x)) (r : (Σ x, Fin (k x)) × I) :
    menuReward c r ∈ Icc (0 : ℝ) 1 := by
  unfold menuReward
  split
  · exact r.2.property
  · exact ⟨le_rfl, zero_le_one⟩

variable (μ : Measure (Σ x, Fin (k x)))

theorem measurable_menuScore (c : Σ x, Fin (k x)) :
    Measurable (menuScore (n := n) μ c) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_menuReward c).comp (measurable_pi_apply i)).const_mul _

theorem menuScore_mem (hn : 0 < n) (c : Σ x, Fin (k x))
    (D : Fin n → (Σ x, Fin (k x)) × I) :
    menuScore μ c D ∈ Icc (0 : ℝ) (μ.real {c})⁻¹ := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold menuScore
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    (menuReward_mem c (D i)).1), ?_⟩
  calc
    _ ≤ (μ.real {c})⁻¹ / n * ∑ _i : Fin n, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => (menuReward_mem c (D i)).2
    _ = _ := by simp [div_mul_cancel₀ _ npos.ne']

variable [IsProbabilityMeasure μ] (κ : Kernel (Σ x, Fin (k x)) I) [IsMarkovKernel κ]

/-- The expected matched outcome equals the logging mass times the cell mean. -/
theorem integral_menuReward (c : Σ x, Fin (k x)) :
    ∫ r, menuReward c r ∂recordLaw μ id κ =
      μ.real {c} * ∫ y, (y : ℝ) ∂κ c := by
  have h (v : Σ x, Fin (k x)) :
      ∫ y, menuReward c (id v, y) ∂κ v =
        ({c} : Set (Σ x, Fin (k x))).indicator (fun _ => ∫ y, (y : ℝ) ∂κ c) v := by
    by_cases eq : v = c
    · subst v
      simp [menuReward]
    · simp [menuReward, eq]
  have hb (r : (Σ x, Fin (k x)) × I) : |menuReward c r| ≤ 1 :=
    (abs_of_nonneg (menuReward_mem c r).1).trans_le (menuReward_mem c r).2
  rw [integral_recordLaw _ measurable_id κ (measurable_menuReward c) hb]
  simp_rw [h]
  rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]

/-- A shifted, one-sided exponential envelope for a cell residual. -/
def menuEnvelope (c : Σ x, Fin (k x)) (b a : ℝ)
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  Real.exp (-|a| * b) * Real.exp (a * (menuScore μ c D - ∫ y, (y : ℝ) ∂κ c))

theorem integrable_menuEnvelope (hn : 0 < n) (c : Σ x, Fin (k x)) (b a : ℝ) :
    Integrable (menuEnvelope μ κ c b a) (logLaw μ id κ n) := by
  refine Integrable.const_mul ?_ _
  refine integrable_of_mem_Icc
    (((measurable_menuScore μ c).sub_const _).const_mul a).exp
    (a := 0) (b := Real.exp (|a| * ((μ.real {c})⁻¹ + 1))) fun D =>
      ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)⟩
  rw [abs_mul]
  have hS := menuScore_mem μ hn c D
  have hV := ruleMean_mem κ c
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hV.2, hS.1, hS.2], by linarith [hS.2, hV.1]⟩

theorem integral_menuEnvelope_le (hn : 0 < n) (c : Σ x, Fin (k x))
    (hp : 0 < μ.real {c}) {b : ℝ} (hb1 : b ≤ 1) {a : ℝ}
    (ha : |a| = n * μ.real {c} * b / 2) :
    ∫ D, menuEnvelope μ κ c b a D ∂logLaw μ id κ n ≤
      Real.exp (-(n : ℝ) * μ.real {c} * b ^ 2 / 4) := by
  let p := μ.real {c}
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmean : ∫ r, menuReward c r ∂recordLaw μ id κ =
      (∫ y, (y : ℝ) ∂κ c) / p⁻¹ := by
    rw [integral_menuReward, div_inv_eq_mul, mul_comm]
  have hak : |a| * p⁻¹ ≤ n := by
    rw [ha]
    change (n : ℝ) * p * b / 2 * p⁻¹ ≤ n
    rw [show (n : ℝ) * p * b / 2 * p⁻¹ = n * b / 2 by dsimp only [p]; field_simp]
    linarith only [npos, mul_le_of_le_one_right npos.le hb1]
  have hm := integral_exp_scaledMean_le (measurable_menuReward c) (menuReward_mem c)
    hn (inv_pos.mpr hp) (ruleMean_mem κ c).2 hmean hak
  unfold menuEnvelope
  rw [integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, ← sq_abs a, ha]
  apply le_of_eq
  congr 1
  field_simp
  ring

end BestPolicyValue.Causal.LogValue
