module

public import BestPolicyValue.Causal.LogValue.HiddenMenuRiskStatement
public import BestPolicyValue.Causal.LogValue.MenuRiskStatement
public import BestPolicyValue.Causal.LogValue.PointMethods
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

/-! # Missing cells in a log

This is the missing-subset argument of Li, Munos and Szepesvári,
Toward Minimax Off-policy Value Estimation (AISTATS 2015, Theorem 1,
first assertion). For optimal value, one can choose an action in the set
separately in each row that meets it. The probability of observing none
of those cells is exact for every fixed log size.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open BestPolicyValue.Foundations.Probability (IsProbVec)
open scoped ENNReal unitInterval

section Deterministic

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]

private def recordAnswers (g : Ω → I) (x : Fin n → Ω) (i : Fin n) := (x i, g (x i))

private theorem logLaw_deterministic (g : Ω → I) (n : ℕ) :
    logLaw μ id (Kernel.deterministic g (measurable_of_finite _)) n =
      (Measure.pi fun _ : Fin n => μ).map (recordAnswers g) := by
  have record : recordLaw μ id (Kernel.deterministic g (measurable_of_finite _)) =
      μ.map (fun x => (x, g x)) := by
    simp [recordLaw, Measure.compProd_deterministic]
  unfold logLaw
  simp only [record]
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => μ)
    (f := fun _ : Fin n => fun x : Ω => (x, g x))
    fun _ => (measurable_of_finite _).aemeasurable).symm

/-- Two deterministic response functions give exactly the same log when
every sampled cell lies outside E. -/
private theorem two_missing_cells (T : Kernel (Fin n → Ω × I) ℝ) [IsMarkovKernel T]
    (E : Set Ω) (g₀ g₁ : Ω → I) (same : ∀ x, x ∉ E → g₀ x = g₁ x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (t ^ 2 * (1 - μ.real E) ^ n / 4) ≤ squaredError
      (logLaw μ id (Kernel.deterministic g₀ (measurable_of_finite _)) n) T 0 ∨
    ENNReal.ofReal (t ^ 2 * (1 - μ.real E) ^ n / 4) ≤ squaredError
      (logLaw μ id (Kernel.deterministic g₁ (measurable_of_finite _)) n) T t := by
  obtain ⟨f, _, _, le⟩ := exists_point_method T
  let P := Measure.pi fun _ : Fin n => μ
  let A : Set (Fin n → Ω) := pi univ fun _ => Eᶜ
  let loss (g : Ω → I) (θ : ℝ) (x : Fin n → Ω) := (f (recordAnswers g x) - θ) ^ 2
  have comp (g : Ω → I) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal (∫ x, loss g θ x ∂P) ≤
        squaredError (logLaw μ id (Kernel.deterministic g (measurable_of_finite _)) n) T θ := by
    have hm : Measurable (fun z => ∫⁻ t, ENNReal.ofReal ((t - θ) ^ 2) ∂T z) :=
      Measurable.lintegral_kernel (by fun_prop)
    have hi : Integrable (loss g θ) P := .of_finite
    rw [squaredError, logLaw_deterministic, lintegral_map hm (measurable_of_finite _),
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
    exact lintegral_mono fun x => le _ θ hθ
  have miss : P.real A = (1 - μ.real E) ^ n := by
    rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    simp [Measure.real, P, A]
  have point (x) : A.indicator (fun _ => t ^ 2 / 2) x ≤ loss g₀ 0 x + loss g₁ t x := by
    by_cases hx : x ∈ A
    · have e : recordAnswers g₀ x = recordAnswers g₁ x := by
        funext i
        exact Prod.ext rfl (same (x i) (hx i (mem_univ i)))
      simp only [indicator_of_mem hx, loss, e]
      nlinarith [sq_nonneg (f (recordAnswers g₁ x) - t/2)]
    · rw [indicator_of_notMem hx]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bound := integral_mono (μ := P) .of_finite .of_finite point
  rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, miss,
    integral_add .of_finite .of_finite] at bound
  rcases le_total (∫ x, loss g₀ 0 x ∂P) (∫ x, loss g₁ t x ∂P) with h | h
  · exact Or.inr ((ENNReal.ofReal_le_ofReal (by linarith)).trans (comp g₁ t ht))
  · exact Or.inl ((ENNReal.ofReal_le_ofReal (by linarith)).trans (comp g₀ 0 ⟨le_rfl, zero_le_one⟩))

end Deterministic

/-- The two witnesses are the all-zero reward rule and the rule paying one
exactly in E. The best policy for the latter earns the full covered mass. -/
theorem hiddenMenuRisk : HiddenMenuRisk := by
  classical
  intro d n k _ μ _ q hq E T _
  let g₀ : (Σ x, Fin (k x)) → I := fun _ => 0
  let g₁ : (Σ x, Fin (k x)) → I := fun v => if v ∈ E then 1 else 0
  let κ₀ := Kernel.deterministic g₀ (measurable_of_finite _)
  let κ₁ := Kernel.deterministic g₁ (measurable_of_finite _)
  have bin₀ (v) : κ₀ v {0, 1} = 1 := by
    simp [κ₀, Kernel.deterministic_apply, g₀]
  have bin₁ (v) : κ₁ v {0, 1} = 1 := by
    by_cases h : v ∈ E <;> simp [κ₁, Kernel.deterministic_apply, g₁, h]
  have val₀ : menuValue q κ₀ = 0 := by
    simp [menuValue, κ₀, Kernel.deterministic_apply, g₀]
  have val₁ : menuValue q κ₁ = menuCoverage q E := by
    unfold menuValue menuCoverage
    refine Finset.sum_congr rfl fun x _ => congrArg (q x * ·) ?_
    simp only [κ₁, Kernel.deterministic_apply, integral_dirac]
    by_cases h : ∃ a, (⟨x, a⟩ : Σ x, Fin (k x)) ∈ E
    · rw [ite_eq_left h]
      obtain ⟨a, ha⟩ := h
      refine le_antisymm (ciSup_le fun b => (g₁ ⟨x, b⟩).2.2) (le_trans (le_of_eq ?_)
        (le_ciSup (Set.finite_range _).bddAbove a))
      simp [g₁, ha]
    · rw [ite_eq_right h]
      simp [g₁, not_exists.mp h]
  have covered : menuCoverage q E ∈ Icc (0 : ℝ) 1 := by
    unfold menuCoverage
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 x) ?_
      split <;> simp
    · refine le_trans ?_ hq.2.le
      refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hq.1 x) ?_
      split <;> simp
  rcases two_missing_cells μ T E g₀ g₁ (fun x hx => by simp [g₀, g₁, hx]) covered with h | h
  · exact ⟨κ₀, inferInstance, bin₀, by rw [val₀]; exact h⟩
  · exact ⟨κ₁, inferInstance, bin₁, by rw [val₁]; exact h⟩

/-- The same bound directly for the infimum over randomized methods. -/
theorem menuRisk_hidden_floor {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    (μ : Measure (Σ x, Fin (k x))) [IsProbabilityMeasure μ]
    (q : Fin d → ℝ) (hq : IsProbVec q) (n : ℕ) (E : Set (Σ x, Fin (k x))) :
    ENNReal.ofReal (menuCoverage q E ^ 2 * (1 - μ.real E) ^ n / 4) ≤ menuRisk μ q n := by
  refine le_iInf₂ fun T hT => ?_
  obtain ⟨κ, hκ, _, lower⟩ := hiddenMenuRisk μ q hq E T
  exact le_iSup₂_of_le κ hκ lower

end BestPolicyValue.Causal.LogValue
