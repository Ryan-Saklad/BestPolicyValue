module

public import BestPolicyValue.Causal.LogValue.LargeMenusStatement
public import BestPolicyValue.Causal.LogValue.PolicyOverlap
import Mathlib.Tactic

@[expose] public section

/-! # A pair of mixtures for a wide menu of actions

The inclusion rate ranges up to 400 L²/k. Its square times k controls the overlap.
When an exponential moment of the overlap costs at most exp(L/2), matching L
moments hides a change in one situation to accuracy 1/(32d).
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability
open Real

variable {d k L n : ℕ}

/-- At any fixed power separation between k and the cube of L, the lower bound
contains the full logarithm of the number of actions up to a constant factor. -/
theorem policyScale_lower (d : ℕ) (hk : 0 < k) (hL : 0 < L) {ρ : ℝ}
    (hρ : 1280000 * (L : ℝ) ^ 3 ≤ (k : ℝ) ^ (1 - ρ)) :
    d * k * (ρ * Real.log k) ≤ policyScale d k L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold policyScale
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_rpow hk']
  apply Real.log_le_log (by positivity)
  calc
    _ = (k : ℝ) / (k : ℝ) ^ (1 - ρ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add hk', show ρ + (1 - ρ) = 1 by ring,
        Real.rpow_one]
    _ ≤ (k : ℝ) / (1280000 * (L : ℝ) ^ 3) := div_le_div_of_nonneg_left hk'.le (by positivity) hρ
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

private theorem exp_hide {G : ℝ}
    (hG : ((2 : ℝ) ^ L) ^ 2 * G ≤ Real.exp (L / 2)) :
    G ≤ (1 / Real.exp (L / 4)) ^ 2 := by
  have h2 : Real.exp (L / 4) ^ 2 ≤ (2 : ℝ) ^ L := by
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (L * Real.log 2) := by
        apply Real.exp_le_exp.2
        push_cast
        nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) L]
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h3 : Real.exp (L / 4) ≤ 2 ^ L * (1 / Real.exp (L / 4)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    rwa [← sq]
  apply le_of_mul_le_mul_left _ (show 0 < ((2 : ℝ) ^ L) ^ 2 by positivity)
  refine hG.trans ?_
  rw [← mul_pow]
  have he : Real.exp (L / 2) = Real.exp (L / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h3 _

private theorem exp_overlap {c : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hn : n * c ≤ Real.log (1 + k / (1280000 * (L : ℝ) ^ 3))) :
    k * ((2 * (400 * (L : ℝ) ^ 2 / k)) ^ 2 *
      (Real.exp (n * c) - 1)) ≤ L / 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : Real.exp (n * c) - 1 ≤ k / (1280000 * (L : ℝ) ^ 3) := by
    rw [sub_le_iff_le_add', ← Real.le_log_iff_exp_le (by positivity)]
    exact hn
  calc
    _ ≤ k * ((2 * (400 * (L : ℝ) ^ 2 / k)) ^ 2 * (k / (1280000 * (L : ℝ) ^ 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hk'.le
    _ = _ := by field_simp; ring

/-- At a given common likelihood weight c, the row priors can be made close
to precision exp(−L/4) with L matched moments. -/
theorem common_policy_mixtures [NeZero k] (hL : 1 ≤ L)
    (hk : 800 * L ^ 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (hn : n * c ≤ Real.log (1 + k / (1280000 * (L : ℝ) ^ 3))) :
    ∃ p q : (Fin k → Bool) → ℝ, IsProbVec p ∧ IsProbVec q ∧
      (7 : ℝ) / 16 ≤ ∑ s, (p s - q s) * (if ∃ a, s a = true then 1 else 0) ∧
      (∑ s, ∑ t, (p s - q s) * (p t - q t) *
        (1 + c * (∑ a, if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
            (1 / Real.exp (L / 4)) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  let B := 400 * (L : ℝ) ^ 2 / k
  have hB : 0 < B := by unfold B; positivity
  have hb : 2 * B ≤ 1 := by
    unfold B
    rw [← mul_div_assoc, div_le_iff₀ hk']
    linarith [show 800 * (L : ℝ) ^ 2 ≤ k by exact_mod_cast hk]
  have hkB : 400 * (L : ℝ) ^ 2 ≤ (k : ℝ) * B := by
    unfold B
    rw [mul_div_cancel₀ _ hk'.ne']
  obtain ⟨p, q, hp, hq, hgap, hm⟩ := exists_policy_priors hL hB hb hkB
  refine ⟨p, q, hp, hq, hgap, exp_hide ?_⟩
  refine (policy_overlap_le (fun s => p s - q s) (2 ^ L) (by positivity) hb hc hm n).trans ?_
  exact Real.exp_le_exp.2 (exp_overlap (NeZero.pos k) hL hn)

/-- Two priors on the sets of good actions in one situation. They separate the
chance of a nonempty set and have small signed second moment for the n-record log. -/
theorem policy_mixtures [NeZero d] [NeZero k] (hL : 1 ≤ L)
    (hd : 32 * (d : ℝ) ≤ Real.exp (L / 4)) (hk : 800 * L ^ 2 ≤ k)
    {M : ℝ} (hn : 4 * M ^ 2 * n ≤ policyScale d k L) :
    ∃ p q : (Fin k → Bool) → ℝ, IsProbVec p ∧ IsProbVec q ∧
      (7 : ℝ) / 16 ≤ ∑ s, (p s - q s) * (if ∃ a, s a = true then 1 else 0) ∧
      (∑ s, ∑ t, (p s - q s) * (p t - q t) *
        (1 + (4 * M ^ 2 / (d * k)) *
          (∑ a, if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
            (1 / (32 * (d : ℝ))) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hk' : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have h : n * (4 * M ^ 2 / (d * k)) ≤ Real.log (1 + k / (1280000 * (L : ℝ) ^ 3)) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    unfold policyScale at hn
    linarith
  obtain ⟨p, q, hp, hq, hgap, hg⟩ := common_policy_mixtures hL hk (by positivity) h
  refine ⟨p, q, hp, hq, hgap, hg.trans ?_⟩
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) hd) _

end BestPolicyValue.Causal.LogValue
