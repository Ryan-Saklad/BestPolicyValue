module

public import BestPolicyValue.Causal.LogValue.HeterogeneousLowerStatement
public import BestPolicyValue.Causal.LogValue.PolicyMixtures
import Mathlib.Tactic

@[expose] public section

/-! # When the sorted logging probabilities determine the risk to constant factors

For a qualifying prefix of length j, the logarithm in the finite testing bound
is at least ρ log j. Clipping at one preserves this comparison, and a missing
cell requires no rank condition.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory Finset

variable {d n L j : ℕ} {k : Fin d → ℕ}
variable {μ : Measure (Σ x, Fin (k x))} {ρ : ℝ}

private theorem noise_bounds (n : ℕ) (p z : ℝ) :
    0 ≤ cellNoise n p z ∧ cellNoise n p z ≤ 1 := by
  unfold cellNoise
  split
  · exact ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem rowLower_bounds [∀ x, NeZero (k x)] (μ : Measure (Σ x, Fin (k x))) (n L : ℕ) (x : Fin d) :
    0 ≤ rowLower μ n L x ∧ rowLower μ n L x ≤ 1 := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : Fin (k x) => prefixLower n L (a.val + 1) (μ.real {⟨x, a⟩}))
  unfold rowLower
  rw [← ha]
  unfold prefixLower
  split_ifs
  · exact noise_bounds _ _ _
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem noise_scaled {p r z w : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (h : r * z ≤ w) :
    Real.sqrt r * cellNoise n p z ≤ cellNoise n p w := by
  have h1 : Real.sqrt r * cellNoise n p z ≤ 1 :=
    (mul_le_of_le_one_left (noise_bounds _ _ _).1 (Real.sqrt_le_one.mpr hr')).trans
      (noise_bounds _ _ _).2
  by_cases hp : 0 < p
  · rw [cellNoise, ite_eq_left hp, cellNoise, ite_eq_left hp]
    refine le_min (by simpa only [cellNoise, ite_eq_left hp] using h1) ?_
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 _) (Real.sqrt_nonneg r)).trans ?_
    rw [← Real.sqrt_mul hr, ← mul_div_assoc]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (by positivity))
  · simpa only [cellNoise, ite_eq_right hp] using h1

private theorem prefix_scaled {p : ℝ} (hj : 0 < j) (hL : 1 ≤ L)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hw : p = 0 ∨ 1280000 * (L : ℝ) ^ 3 ≤ (j : ℝ) ^ (1 - ρ)) :
    Real.sqrt (ρ / 2) * cellNoise n p (1 + Real.log j) ≤ prefixLower n L j p := by
  unfold prefixLower
  by_cases hp : 0 < p
  · have hw' := hw.resolve_left hp.ne'
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hlower : 1280000 * (L : ℝ) ^ 3 ≤ j := by
      refine hw'.trans ?_
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hj1 (show 1 - ρ ≤ 1 by linarith)
    have hlarge : 800 * L ^ 2 ≤ j := by
      have h2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 :=
        pow_le_pow_right₀ hL1 (by decide)
      have : 800 * (L : ℝ) ^ 2 ≤ j := by nlinarith
      exact_mod_cast this
    rw [ite_eq_left hp, ite_eq_left hlarge]
    apply noise_scaled (by positivity) (by linarith)
    have hlog : 1 ≤ Real.log j := by
      apply (Real.le_log_iff_exp_le (by linarith)).mpr
      linarith [Real.exp_one_lt_d9, one_le_pow₀ hL1 (n := 3)]
    have hs := policyScale_lower 1 hj hL hw'
    unfold policyScale at hs
    have hs' := le_of_mul_le_mul_left hs (show 0 < (↑(1 : ℕ) : ℝ) * j by positivity)
    nlinarith
  · rw [ite_eq_right hp, cellNoise, ite_eq_right hp, mul_one]
    exact Real.sqrt_le_one.mpr (by linarith)

/-- The lower uncertainty is at least a fixed fraction of the sorted upper
uncertainty if a maximizing rank is sufficiently large or has no coverage. -/
theorem wideMenu_comparison {x : Fin d} (hL : 1 ≤ L)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hw : WideMenu μ n L ρ x) :
    Real.sqrt (ρ / 2) * rowUpper μ n x ≤ rowLower μ n L x := by
  obtain ⟨a, ha, hw⟩ := hw
  rw [ha]
  refine le_trans ?_ (le_ciSup (f := fun b : Fin (k x) =>
    prefixLower n L (b.val + 1) (μ.real {⟨x, b⟩})) (Set.finite_range _).bddAbove a)
  simpa only [Nat.cast_succ] using
    prefix_scaled (n := n) (p := μ.real {⟨x, a⟩}) (Nat.succ_pos a.val) hL hρ hρ'
      (by simpa only [Nat.cast_succ] using hw)

/-- A qualifying subset suffices. Contributions from the remaining rows are discarded. -/
theorem wideMenu_subset [∀ x, NeZero (k x)] (q : Fin d → ℝ) (hq : IsProbVec q)
    (L : Fin d → ℕ) (hL : ∀ x, 1 ≤ L x) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (S : Finset (Fin d)) (hw : ∀ x ∈ S, 0 < q x → WideMenu μ n (L x) ρ x) :
    ρ * (∑ x ∈ S, q x * rowUpper μ n x) ^ 2 / 200 ≤
      (∑ x, q x * rowLower μ n (L x) x) ^ 2 / 100 := by
  have h : Real.sqrt (ρ / 2) * (∑ x ∈ S, q x * rowUpper μ n x) ≤
      ∑ x, q x * rowLower μ n (L x) x := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => mul_nonneg (hq.1 x) (rowLower_bounds μ n (L x) x).1))
    refine sum_le_sum fun x hx => ?_
    rcases (hq.1 x).eq_or_lt with he | hp
    · simp [← he]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wideMenu_comparison (hL x) hρ hρ' (hw x hx hp)) hp.le
  have h0 : 0 ≤ ∑ x ∈ S, q x * rowUpper μ n x := by
    refine sum_nonneg fun x _ => mul_nonneg (hq.1 x) ?_
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
      (f := fun a : Fin (k x) => cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)))
    unfold rowUpper
    rw [← ha]
    exact (noise_bounds _ _ _).1
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) h0) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
  linarith

end BestPolicyValue.Causal.LogValue
