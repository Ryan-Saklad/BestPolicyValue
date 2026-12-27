module

public import BestPolicyValue.Causal.LogValue.HeterogeneousDesignStatement
public import BestPolicyValue.Causal.LogValue.HeterogeneousUpper
public import BestPolicyValue.Causal.LogValue.HeterogeneousRanks
public import BestPolicyValue.Foundations.Probability.Bridges

@[expose] public section

/-! # Equal allocation within each contextual menu

For any fixed context weights m, assigning mass m x / k x to each action
of row x makes the largest rank determine that row's error bound. The
construction is simultaneous in the target population.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open BestPolicyValue.Foundations.Probability (IsProbVec toMeasure toMeasure_real_singleton)
open scoped ENNReal unitInterval

variable {d : ℕ} {m : Fin d → ℝ}

/-- An equal allocation over each menu defines a joint logging law even
if a whole row receives zero mass. -/
theorem exists_uniformMenuDesign (k : Fin d → ℕ) [∀ x, NeZero (k x)] (hm : IsProbVec m) :
    ∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧ MenuSorted μ ∧
      ∀ (x : Fin d) (a : Fin (k x)), μ.real {⟨x, a⟩} = m x / k x := by
  let p := fun c : Σ x, Fin (k x) => m c.1 / k c.1
  have hp : IsProbVec p := by
    refine ⟨fun c => div_nonneg (hm.nonneg c.1) (by positivity), ?_⟩
    rw [Fintype.sum_sigma, ← hm.sum_eq_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne : 0 < (k x : ℝ) := by exact_mod_cast NeZero.pos (k x)
    dsimp only [p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hne.ne']
  refine ⟨toMeasure p hp, inferInstance, ?_, fun x a => toMeasure_real_singleton hp ⟨x, a⟩⟩
  intro x a b _
  simp only [toMeasure_real_singleton, p, le_refl]

/-- With equal cell masses in a row, the last rank attains its maximum
logarithmic radius. -/
theorem rowUpper_uniform {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    {μ : Measure (Σ x, Fin (k x))}
    (h : ∀ (x : Fin d) (a : Fin (k x)), μ.real {⟨x, a⟩} = m x / k x)
    (n : ℕ) (x : Fin d) :
    rowUpper μ n x = cellNoise n (m x / k x) (1 + Real.log (k x)) := by
  apply le_antisymm
  · apply ciSup_le
    intro a
    rw [h x a]
    have hlog : 0 ≤ Real.log ((a.val : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (by positivity))
    have ha : (a.val : ℝ) + 1 ≤ k x := by exact_mod_cast Nat.succ_le_of_lt a.isLt
    exact cellNoise_rank_mono le_rfl (by positivity) (add_le_add le_rfl
      (Real.log_le_log (by positivity) ha))
  · have hk := NeZero.pos (k x)
    let a : Fin (k x) := ⟨k x - 1, by omega⟩
    have ha : (a.val : ℝ) + 1 = k x := by
      exact_mod_cast (show a.val + 1 = k x by dsimp only [a]; omega)
    have hle := le_ciSup (Set.finite_range (fun i : Fin (k x) =>
      cellNoise n (μ.real {⟨x, i⟩}) (1 + Real.log ((i.val : ℝ) + 1)))).bddAbove a
    rw [h x a, ha] at hle
    exact hle

/-- Equal allocation within rows gives an explicit design bound in the
row masses alone, uniformly over outcome kernels. -/
theorem uniformMenuDesign : UniformMenuDesign := by
  intro d n k hk hn m hm
  obtain ⟨μ, hμ, hs, hp⟩ := exists_uniformMenuDesign k hm
  refine ⟨μ, hμ, hs, hp, fun q hq => ?_⟩
  obtain ⟨T, hT, _, hbound⟩ := heterogeneousUpper hn μ q hq
  refine ⟨T, hT, ?_⟩
  intro κ hκ
  simpa only [rowUpper_uniform hp] using hbound κ

end BestPolicyValue.Causal.LogValue
