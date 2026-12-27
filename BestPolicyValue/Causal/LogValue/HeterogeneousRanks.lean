module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! # Optimal rank assignment within a menu

Logarithmic rank penalties belong on more frequently logged actions.
Indeed, among the first j actions some action must receive rank at least
j in any permutation. Ties of the logging masses are unrestricted.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory

/-- More observations and a smaller logarithmic penalty reduce cell uncertainty. -/
theorem cellNoise_rank_mono {n : ℕ} {p p' z z' : ℝ} (hp : p' ≤ p)
    (hz : 0 ≤ z) (hzz : z ≤ z') : cellNoise n p z ≤ cellNoise n p' z' := by
  by_cases hp' : 0 < p'
  · rw [cellNoise, ite_eq_left (hp'.trans_le hp), cellNoise, ite_eq_left hp']
    refine min_le_min le_rfl (Real.sqrt_le_sqrt ?_)
    by_cases hn : n = 0
    · simp [hn]
    have npos : 0 < (n : ℝ) := by positivity
    exact (div_le_div_of_nonneg_left hz (mul_pos npos hp')
      (mul_le_mul_of_nonneg_left hp npos.le)).trans
        (div_le_div_of_nonneg_right hzz (mul_pos npos hp').le)
  · simp only [cellNoise, ite_eq_right hp']
    split
    · exact min_le_left _ _
    · exact le_rfl

/-- For a row ordered by increasing probability, no permutation of ranks
can reduce the largest cell radius. The estimator itself does not use the ranks. -/
theorem rowUpper_min_rank_assignment {d : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)]
    {μ : Measure (Σ x, Fin (k x))} (hs : MenuSorted μ) (n : ℕ) (x : Fin d)
    (σ : Equiv.Perm (Fin (k x))) :
    rowUpper μ n x ≤ ⨆ a : Fin (k x),
      cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log (((σ a).val : ℝ) + 1)) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun a : Fin (k x) =>
    cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)))
  have hex : ∃ a, a ≤ i ∧ i ≤ σ a := by
    by_contra! he
    have hcard : (Finset.Iic i).card ≤ (Finset.Iio i).card :=
      Finset.card_le_card_of_injOn σ
        (fun a ha => Finset.mem_Iio.mpr (he a (Finset.mem_Iic.mp ha))) σ.injective.injOn
    rw [Fin.card_Iic, Fin.card_Iio] at hcard
    omega
  obtain ⟨a, ha, hia⟩ := hex
  rw [rowUpper, ← hi]
  have hlog : 0 ≤ Real.log ((i.val : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hcast : (i.val : ℝ) ≤ (σ a).val := Nat.cast_le.mpr hia
  refine le_trans (cellNoise_rank_mono (hs x ha) (by positivity)
    (add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add hcast le_rfl)))) ?_
  exact le_ciSup (Set.finite_range (fun j : Fin (k x) =>
    cellNoise n (μ.real {⟨x, j⟩}) (1 + Real.log (((σ j).val : ℝ) + 1)))).bddAbove a

end BestPolicyValue.Causal.LogValue
