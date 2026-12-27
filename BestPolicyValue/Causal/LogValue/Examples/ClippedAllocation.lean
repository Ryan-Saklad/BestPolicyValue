module

public import BestPolicyValue.Causal.LogValue.MenuAllocationSharpStatement
public import BestPolicyValue.Causal.LogValue.MenuAllocation
import Mathlib.Tactic

@[expose] public section

/-! # A sharp two-row example for the clipped allocation

The scalar rule puts 4/9 of the records in the one-action menu and 5/9 in a
six-action menu. The exposure objective would put all records in the first.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue.Examples

open BestPolicyValue.Foundations.Probability (IsProbVec)

private theorem first_noise :
    cellNoise 9 ((4/9) / 1) (1 + Real.log 1) = 1/2 := by
  have h : Real.sqrt ((1 : ℝ)/4) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [cellNoise, Real.log_one, h]

private theorem second_noise :
    cellNoise 9 ((5/9) / 6) (1 + Real.log 6) = 1 := by
  rw [cellNoise, ite_eq_left (by positivity), min_eq_left]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  norm_num
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]

private theorem full_noise :
    cellNoise 9 (1 / 1) (1 + Real.log 1) = 1/3 := by
  have h : Real.sqrt ((1 : ℝ)/9) = 1/3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [cellNoise, Real.log_one, h]

/-- The ratio 27/23 for the clipped sampling radius is exact. -/
theorem menuAllocationSharp : MenuAllocationSharp := by
  let k (x : Fin 2) : ℕ := if x = 0 then 1 else 6
  let q (x : Fin 2) : ℝ := if x = 0 then 8/13 else 5/13
  let m (x : Fin 2) : ℝ := if x = 0 then 1 else 0
  have hk (x) : 0 < k x := by unfold k; split <;> norm_num
  have : ∀ x, NeZero (k x) := fun x => ⟨(hk x).ne'⟩
  have hq : IsProbVec q := by
    constructor
    · intro x
      unfold q
      split <;> norm_num
    · norm_num [Fin.sum_univ_two, q]
  have hm : IsProbVec m := by
    constructor
    · intro x
      unfold m
      split <;> norm_num
    · norm_num [Fin.sum_univ_two, m]
  let t : ℝ := ((1 : ℝ)/13) ^ ((3 : ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t ^ 3 = 1/13 := by
    simpa only [t, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (x := (1 : ℝ) / 13) (by norm_num) (show (3 : ℕ) ≠ 0 by decide)
  have h1 : min (8/13) (t * menuLoad 1 (8/13)) = 4/13 := by
    have h : t * menuLoad 1 (8/13) = 4/13 := by
      apply (pow_left_inj₀ (mul_nonneg ht.le (load_nonneg (by decide) _)) (by norm_num)
        (show (3 : ℕ) ≠ 0 by decide)).mp
      rw [mul_pow, ht3, load_cubed (by decide)]
      norm_num
    rw [h]
    norm_num
  have h2 : min (5/13) (t * menuLoad 6 (5/13)) = 5/13 := by
    apply min_eq_left
    apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg ht.le (load_nonneg (by decide) _))
      (show (3 : ℕ) ≠ 0 by decide)).mp
    rw [mul_pow, ht3, load_cubed (by decide)]
    norm_num
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]
  have hb : MenuBalance 9 k q t := by
    refine ⟨ht, ?_⟩
    norm_num [menuProfile, Fin.sum_univ_two, ht3, q, k, h1, h2]
  obtain ⟨hprob, _, hmin⟩ := (menuAllocation (k := k) (by decide : 0 < 9) q hq).2 t hb
  have hm0 : balancedMenuMass 9 k q t 0 = 4 / 9 := by
    norm_num [balancedMenuMass, k, q, ht3, h1]
  have hm1 : balancedMenuMass 9 k q t 1 = 5 / 9 := by
    norm_num [balancedMenuMass, k, q, ht3, h2]
  have hc : menuExposure 9 k q (balancedMenuMass 9 k q t) = 9/13 := by
    rw [menuExposure, Fin.sum_univ_two, hm0, hm1]
    simp only [k, q, Nat.cast_one, Nat.cast_ofNat, ite_eq_left rfl,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rw [first_noise, second_noise]
    norm_num
  have hd : menuExposure 9 k q m = 23/39 := by
    rw [menuExposure, Fin.sum_univ_two]
    simp only [k, q, m, Nat.cast_one, Nat.cast_ofNat, ite_eq_left rfl,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rw [full_noise]
    norm_num [cellNoise]
  refine ⟨k, q, m, t, hk, hq, hm, hb, hprob, by rw [hd]; norm_num,
    by rw [hc, hd]; norm_num, ?_⟩
  intro w hw
  have h := hmin w hw
  rw [ht3] at h
  rw [hd]
  norm_num at h ⊢
  exact h

end BestPolicyValue.Causal.LogValue.Examples
