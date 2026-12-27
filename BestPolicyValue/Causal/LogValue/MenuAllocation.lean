module

public import BestPolicyValue.Causal.LogValue.MenuAllocationStatement
import Mathlib.Tactic

@[expose] public section

/-! # A finite allocation rule with a cap for poorly sampled contexts

Two-thirds powers of population proportions have precedents in the treatment
selection problem of Hu, Zhu, Brunskill and Wager (2024), Theorem 2.1, and
the context selection problem of Shahverdikondori, Etesami and Kiyavash (2026),
Lemma 3.3. Here the row cost depends on menu size and includes the price of
a fixed design. A positive root controls the capped objective even for very small
samples. The lower bound on that objective follows from a cubic inequality.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open Finset

variable {d n j : ℕ} {k : Fin d → ℕ} {q m : Fin d → ℝ} {t u a b : ℝ}

theorem menu_log_pos (hj : 0 < j) : 0 < 1 + Real.log j := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg h)

theorem load_nonneg (hj : 0 < j) (a : ℝ) : 0 ≤ menuLoad j a := by
  have := menu_log_pos hj
  unfold menuLoad
  positivity

theorem load_cubed (hj : 0 < j) (a : ℝ) :
    menuLoad j a ^ 3 = a ^ 2 * j * (1 + Real.log j) := by
  have h := menu_log_pos hj
  simpa only [menuLoad, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x := a ^ 2 * j * (1 + Real.log j))
      (by positivity) (show (3 : ℕ) ≠ 0 by decide)

theorem le_load (hj : 0 < j) (ha : 0 ≤ a) (ha' : a ≤ 1) : a ≤ menuLoad j a := by
  apply (pow_le_pow_iff_left₀ ha (load_nonneg hj _) (show (3 : ℕ) ≠ 0 by decide)).mp
  rw [load_cubed hj, pow_succ]
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  calc
    _ ≤ a ^ 2 * j := mul_le_mul_of_nonneg_left (ha'.trans h1) (sq_nonneg _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.log_nonneg h1))

private theorem balance_unique (hn : 0 < n) (hq : IsProbVec q)
    (ht : MenuBalance n k q t) (hu : MenuBalance n k q u) : t ≤ u := by
  have htp := ht.1
  have hup := hu.1
  by_contra! h
  have hmul : u * menuProfile k q t ≤ t * menuProfile k q u := by
    unfold menuProfile
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_min_of_nonneg _ _ hup.le, mul_min_of_nonneg _ _ htp.le, mul_left_comm u t]
    exact min_le_min (mul_le_mul_of_nonneg_right h.le (hq.1 x)) le_rfl
  rw [← ht.2, ← hu.2] at hmul
  have hpos : 0 < (n : ℝ) * t * u := by positivity
  have hs : u ^ 2 < t ^ 2 := pow_lt_pow_left₀ h hup.le (by decide)
  linarith [mul_lt_mul_of_pos_left hs hpos]

/-- The positive root is unique. The interval [1/n,1] always brackets it. -/
theorem existsUnique_menuBalance [∀ x, NeZero (k x)] (hn : 0 < n) (hq : IsProbVec q) :
    ∃! t, MenuBalance n k q t := by
  let F (s : ℝ) := n * s ^ 3 - menuProfile k q s
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by positivity
  have hi : (1 : ℝ) / n ≤ 1 := (div_le_one hn').mpr hn1
  have hc : Continuous F := by
    unfold F menuProfile
    fun_prop
  have lo : F (1 / n) ≤ 0 := by
    apply sub_nonpos.mpr
    calc
      (n : ℝ) * ((1 : ℝ) / n) ^ 3 = ((1 : ℝ) / n) ^ 2 := by field_simp
      _ ≤ (1 : ℝ) / n := by nlinarith [show (0 : ℝ) ≤ 1 / n by positivity]
      _ = ∑ x, (1 / (n : ℝ)) * q x := by rw [← mul_sum, hq.2, mul_one]
      _ ≤ _ := sum_le_sum fun x _ => le_min
        (mul_le_of_le_one_left (hq.1 x) hi)
        (mul_le_mul_of_nonneg_left (le_load (NeZero.pos (k x)) (hq.1 x) (hq.le_one x))
          (by positivity))
  have hi' : 0 ≤ F 1 := by
    apply sub_nonneg.mpr
    rw [one_pow, mul_one]
    refine le_trans ?_ hn1
    rw [← hq.2]
    exact sum_le_sum fun _ _ => min_le_left _ _
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc hi hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F (1 / n)) (F 1) from ⟨lo, hi'⟩)
  have hb : MenuBalance n k q s := ⟨lt_of_lt_of_le (by positivity) hs.1, sub_eq_zero.mp h⟩
  exact ⟨s, hb, fun x hx => le_antisymm (balance_unique hn hq hx hb)
    (balance_unique hn hq hb hx)⟩

theorem noise_identity (hn : 0 < n) (hj : 0 < j) (hb : 0 < b) (a : ℝ) :
    (n : ℝ) * b * (a * Real.sqrt ((1 + Real.log j) / (n * (b / j)))) ^ 2 =
      menuLoad j a ^ 3 := by
  have hz := menu_log_pos hj
  rw [mul_pow, Real.sq_sqrt (by positivity), load_cubed hj]
  field_simp

theorem balance_row_upper (hn : 0 < n) (hj : 0 < j)
    (ha : 0 ≤ a) (ht : 0 < t) :
    a * cellNoise n (min a (t * menuLoad j a) / (n * t ^ 3) / j) (1 + Real.log j) ≤
      min a (t * menuLoad j a) := by
  by_cases h : a ≤ t * menuLoad j a
  · rw [min_eq_left h]
    apply mul_le_of_le_one_right ha
    unfold cellNoise
    split
    · exact min_le_left _ _
    · exact le_rfl
  have h' := lt_of_not_ge h
  rw [min_eq_right h'.le]
  have ha' := lt_of_le_of_lt (mul_nonneg ht.le (load_nonneg hj a)) h'
  have hz := menu_log_pos hj
  have hl : 0 < menuLoad j a := by
    unfold menuLoad
    positivity
  let m := t * menuLoad j a / (n * t ^ 3)
  have hm : 0 < m := by unfold m; positivity
  change a * cellNoise n (m / j) (1 + Real.log j) ≤ _
  rw [cellNoise, ite_eq_left (by positivity)]
  refine (mul_le_mul_of_nonneg_left (min_le_right 1 _) ha).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2 : ℕ) ≠ 0 by decide)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) * m by positivity)
  rw [noise_identity hn hj hm a]
  exact le_of_eq (by unfold m; field_simp)

/-- Cubic inequality for the untruncated sampling cost. -/
theorem uncapped_balance_row_lower (hn : 0 < n) (hj : 0 < j)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t * menuLoad j a ≤ a * Real.sqrt ((1 + Real.log j) / (n * (b / j))) +
      (4/27) * (n * t ^ 3) * b := by
  let y := a * Real.sqrt ((1 + Real.log j) / (n * (b / j)))
  let x := t * menuLoad j a
  have hz := menu_log_pos hj
  have hy : 0 < y := by unfold y; positivity
  have hx : 0 ≤ x := mul_nonneg ht.le (load_nonneg hj a)
  have hxy : (n * t ^ 3) * b * y ^ 2 = x ^ 3 := by
    unfold x y
    rw [mul_pow t, ← noise_identity hn hj hb a]
    ring
  change x ≤ y + 4 / 27 * (n * t ^ 3) * b
  apply le_of_mul_le_mul_right _ (show 0 < y ^ 2 by positivity)
  have aux : 0 ≤ (2 * x - 3 * y) ^ 2 * (x + 3 * y) := by positivity
  linarith

theorem balance_row_lower (hn : 0 < n) (hj : 0 < j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    min a (t * menuLoad j a) ≤ a * cellNoise n (b / j) (1 + Real.log j) +
      (4/27) * (n * t ^ 3) * b := by
  have h0 : 0 ≤ 4/27 * (n * t ^ 3) * b := by positivity
  rcases ha.eq_or_lt with h | ha'
  · exact (min_le_left _ _).trans (by simpa [← h] using h0)
  unfold cellNoise
  rcases hb.eq_or_lt with h | hb'
  · rw [← h, zero_div, ite_eq_right (lt_irrefl _), mul_one]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_left (by positivity), mul_min_of_nonneg _ _ ha, mul_one, ← min_add_add_right]
  refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_right h0)) ?_
  refine (min_le_right _ _).trans ?_
  exact uncapped_balance_row_lower hn hj ha' hb' ht

/-- The cap controls the cost of assigning very few records to small populations. -/
theorem menuAllocation : MenuAllocation := by
  intro d n k _ hn q hq
  refine ⟨existsUnique_menuBalance hn hq, ?_⟩
  intro t ht
  have ht' := ht.1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    exact div_nonneg (le_min (hq.1 x) (mul_nonneg ht'.le (load_nonneg (NeZero.pos _) _)))
      (by positivity)
  · unfold balancedMenuMass
    rw [← sum_div]
    exact (congrArg (fun r : ℝ => r / (n * t ^ 3)) ht.2.symm).trans
      (div_self (by positivity))
  · rw [ht.2]
    exact sum_le_sum fun x _ => balance_row_upper hn (NeZero.pos (k x)) (hq.1 x) ht'
  · intro m hm
    have h := sum_le_sum (s := univ) fun x _ =>
      balance_row_lower hn (NeZero.pos (k x)) (hq.1 x) (hm.1 x) ht'
    rw [sum_add_distrib, ← mul_sum, hm.2, mul_one] at h
    change menuProfile k q t ≤ menuExposure n k q m + 4/27 * (n * t ^ 3) at h
    rw [← ht.2] at h
    linarith

end BestPolicyValue.Causal.LogValue
