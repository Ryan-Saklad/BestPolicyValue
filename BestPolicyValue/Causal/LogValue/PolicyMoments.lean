module

public import BestPolicyValue.Foundations.Probability.Bernoulli
public import BestPolicyValue.Foundations.Probability.Product
public import BestPolicyValue.Statistics.RareCells.VanishingMoments
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

/-! # Two priors for the set of good actions in a situation

Conditional on a random rate θ, each action is good independently with probability θ.
The rate laws match through degree L. They still give markedly different probabilities of
having at least one good action. The construction uses signed weights as in the moment
method for support size estimation (Wu and Yang, 2019). The underlying approximation
obstruction for optimal policy value is identified in the CausalSmith joint frontier study.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability
open Finset

variable {k : ℕ}

/-- Conditional law of the good actions when their common probability is θ. -/
def goodSetLaw (k : ℕ) (θ : ℝ) : (Fin k → Bool) → ℝ :=
  tensor (fun _ : Fin k => bernoulliVec θ)

theorem goodSetLaw_prob {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    IsProbVec (goodSetLaw k θ) :=
  isProbVec_tensor fun _ => isProbVec_bernoulliVec hθ hθ'

/-- The test that every action in U is good. -/
def goodOn (U : Finset (Fin k)) (s : Fin k → Bool) : ℝ :=
  ∏ a ∈ U, if s a = true then (1 : ℝ) else 0

theorem goodOn_insert (a : Fin k) (U : Finset (Fin k)) (s : Fin k → Bool) :
    goodOn (insert a U) s = goodOn U s * (if s a = true then 1 else 0) := by
  by_cases ha : a ∈ U
  · rw [insert_eq_of_mem ha]
    by_cases hs : s a = true
    · simp [hs]
    · have hz : goodOn U s = 0 := Finset.prod_eq_zero ha (by simp [hs])
      simp [hz]
  · rw [goodOn, prod_insert ha, mul_comm]
    rfl

theorem goodOn_mean (θ : ℝ) (U : Finset (Fin k)) :
    ∑ s, goodSetLaw k θ s * goodOn U s = θ ^ U.card := by
  let f (a : Fin k) (b : Bool) :=
    bernoulliVec θ b * (if a ∈ U then if b = true then (1 : ℝ) else 0 else 1)
  have he (s : Fin k → Bool) : goodSetLaw k θ s * goodOn U s = ∏ a, f a (s a) := by
    simp only [f, prod_mul_distrib, prod_ite_mem_eq, goodSetLaw, tensor, goodOn]
  have hs (a : Fin k) : ∑ b, f a b = if a ∈ U then θ else 1 := by
    by_cases h : a ∈ U <;> simp [h, f, bernoulliVec]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  simp only [hs, prod_ite_mem_eq, prod_const]

private theorem nonempty_mean {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (∑ s, goodSetLaw k θ s * (if ∃ a, s a = true then 1 else 0)) = 1 - (1 - θ) ^ k := by
  let z : Fin k → Bool := fun _ => false
  have he (s : Fin k → Bool) :
      goodSetLaw k θ s * (if ∃ a, s a = true then 1 else 0) =
      goodSetLaw k θ s - if s = z then goodSetLaw k θ s else 0 := by
    by_cases h : ∃ a, s a = true
    · have hs : s ≠ z := by
        rintro rfl
        simp [z] at h
      simp [h, hs]
    · have hs : s = z := by
        funext a
        exact Bool.eq_false_iff.2 fun ha => h ⟨a, ha⟩
      simp [hs]
  simp_rw [he]
  rw [sum_sub_distrib, (goodSetLaw_prob hθ hθ').sum_eq_one, sum_ite_eq' _ z]
  simp [goodSetLaw, tensor, bernoulliVec, z]

private theorem empty_small {θ : ℝ} (hθ : θ ≤ 1) (h : 4 ≤ (k : ℝ) * θ) :
    |(1 - θ) ^ k| ≤ 1 / 16 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    convert pow_le_pow_left₀ (by norm_num) h2 4 using 1
    · norm_num
    · rw [← Real.exp_nat_mul]
      norm_num
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.2 hθ) _)]
  calc
    _ ≤ Real.exp (-θ) ^ k := pow_le_pow_left₀ (sub_nonneg.2 hθ)
      (by linarith [Real.add_one_le_exp (-θ)]) _
    _ = Real.exp (k * -θ) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 16 := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h16

variable {m : ℕ}

private def rateMix (k : ℕ) (θ w : Fin m → ℝ) (b : ℝ) (s : Fin k → Bool) : ℝ :=
  (∑ i, w i * goodSetLaw k (θ i) s) + b * goodSetLaw k 0 s

private theorem rateMix_prob {θ w : Fin m → ℝ} {b : ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hs : ∑ i, w i + b = 1) :
    IsProbVec (rateMix k θ w b) := by
  have hp (i : Fin m) : IsProbVec (goodSetLaw k (θ i)) :=
    goodSetLaw_prob (hθ i).1 (hθ i).2
  have hz : IsProbVec (goodSetLaw k 0) := goodSetLaw_prob le_rfl zero_le_one
  constructor
  · exact fun s => add_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) ((hp i).nonneg s))
      (mul_nonneg hb (hz.nonneg s))
  · unfold rateMix
    rw [sum_add_distrib, sum_comm, ← mul_sum, hz.sum_eq_one]
    simpa only [← mul_sum, (hp _).sum_eq_one, mul_one] using hs

private theorem rateMix_diff (θ ξ : Fin m → ℝ) (g : (Fin k → Bool) → ℝ) :
    (∑ s, (rateMix k θ (fun i => (|ξ i| + ξ i) / 2) (1 / 4) s -
      rateMix k θ (fun i => (|ξ i| - ξ i) / 2) (3 / 4) s) * g s) =
      (∑ i, ξ i * ∑ s, goodSetLaw k (θ i) s * g s) -
        (1 / 2) * ∑ s, goodSetLaw k 0 s * g s := by
  simp only [rateMix, sub_mul, add_mul, sum_mul, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [sum_comm, sum_comm (f := fun s i => (|ξ i| - ξ i) / 2 * goodSetLaw k (θ i) s * g s)]
  rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib, sub_eq_add_neg]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intros
    ring

private theorem moments_large {B : ℝ} {θ ξ : Fin m → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ B) (hξ : ∑ i, |ξ i| = 1)
    {L j : ℕ} (hj : L ≤ j) :
    |(2 : ℝ) ^ L * ∑ i, ξ i * θ i ^ j| ≤ (2 * B) ^ j := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ L by positivity), mul_pow]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) ?_ (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |ξ i| * B ^ j := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hθ i).1 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hθ i).1 (hθ i).2 _) (abs_nonneg _)
    _ = _ := by rw [← sum_mul, hξ, one_mul]

/-- Two priors differ in the probability of some good action by at least 7/16. Their
difference on any specified conjunction of good actions, even after scaling by 2^L, is
bounded by the conjunction probability at common rate 2B. -/
theorem exists_policy_priors {L : ℕ} (hL : 1 ≤ L) {B : ℝ}
    (hB : 0 < B) (hb : 2 * B ≤ 1) (hk : 400 * (L : ℝ) ^ 2 ≤ k * B) :
    ∃ p q : (Fin k → Bool) → ℝ, IsProbVec p ∧ IsProbVec q ∧
      (7 : ℝ) / 16 ≤ ∑ s, (p s - q s) * (if ∃ a, s a = true then 1 else 0) ∧
      ∀ U : Finset (Fin k),
        |(2 : ℝ) ^ L * ∑ s, (p s - q s) * goodOn U s| ≤ (2 * B) ^ U.card := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  let α := 1 / (100 * (L : ℝ) ^ 2)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨m, v, ξ, hv, hξ, hs, hm⟩ := BestPolicyValue.Statistics.RareCells.exists_signed_weights
    (j := 1) le_rfl hL ha (by norm_num; unfold α; field_simp; norm_num)
  let θ (i : Fin m) := B * v i
  have hθ (i : Fin m) : 0 ≤ θ i ∧ θ i ≤ B :=
    ⟨mul_nonneg hB.le (ha.le.trans (hv i).1), mul_le_of_le_one_right hB.le (hv i).2⟩
  have hθ' (i : Fin m) : 0 ≤ θ i ∧ θ i ≤ 1 :=
    ⟨(hθ i).1, (hθ i).2.trans (by linarith)⟩
  have hk' (i : Fin m) : 4 ≤ k * θ i := by
    calc
      _ ≤ k * B * α := by
        unfold α
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        linarith
      _ ≤ k * θ i := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hv i).1 hB.le) (by positivity)
  let p := rateMix k θ (fun i => (|ξ i| + ξ i) / 2) (1 / 4)
  let q := rateMix k θ (fun i => (|ξ i| - ξ i) / 2) (3 / 4)
  have hp : IsProbVec p := rateMix_prob hθ' (fun i => by linarith [neg_le_abs (ξ i)])
    (by norm_num) (by rw [← sum_div, sum_add_distrib, hξ, hs]; norm_num)
  have hq : IsProbVec q := rateMix_prob hθ' (fun i => by linarith [le_abs_self (ξ i)])
    (by norm_num) (by rw [← sum_div, sum_sub_distrib, hξ, hs]; norm_num)
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · unfold p q
    rw [rateMix_diff]
    have he (i : Fin m) := nonempty_mean (k := k) (hθ' i).1 (hθ' i).2
    simp only [he, nonempty_mean (k := k) (θ := 0) le_rfl zero_le_one,
      sub_zero, one_pow, sub_self, mul_zero, mul_sub, mul_one, sum_sub_distrib, hs]
    suffices ∑ i, ξ i * (1 - θ i) ^ k ≤ 1 / 16 by linarith
    refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    calc
      _ ≤ ∑ i, |ξ i| * (1 / 16 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (empty_small (hθ' i).2 (hk' i)) (abs_nonneg _)
      _ = _ := by rw [← sum_mul, hξ, one_mul]
  · intro U
    by_cases hu : U.card = 0
    · rw [card_eq_zero.mp hu]
      simp [goodOn, sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one]
    unfold p q
    rw [rateMix_diff]
    simp only [goodOn_mean, zero_pow hu, mul_zero, sub_zero]
    by_cases hj : U.card ≤ L
    · have hzero : ∑ i, ξ i * θ i ^ U.card = 0 := by
        simp only [θ, mul_pow, ← mul_assoc, mul_right_comm (ξ _) (B ^ U.card)]
        rw [← sum_mul, hm _ (Nat.one_le_iff_ne_zero.mpr hu) hj, zero_mul]
      rw [hzero, mul_zero, abs_zero]
      positivity
    · exact moments_large hθ hξ (le_of_not_ge hj)

end BestPolicyValue.Causal.LogValue
