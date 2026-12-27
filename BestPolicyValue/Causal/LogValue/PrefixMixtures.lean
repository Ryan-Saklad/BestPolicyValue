module

public import BestPolicyValue.Causal.LogValue.HeterogeneousMenusStatement
public import BestPolicyValue.Causal.LogValue.PolicyMixtures
public import BestPolicyValue.Foundations.Probability.CouplingSet
import Mathlib.Tactic

@[expose] public section

/-! # Lower bounds from unequal logging probabilities within a context

Use a prefix of actions ordered by increasing probability. The two priors mark good
actions only in this prefix. Its largest probability bounds the signed second moment
by monotonicity in the individual overlap weights. If a cell is absent one can change
that cell alone and leave the log law unchanged.

The reduction from the upper tail of a hidden number of good actions to testing
mixtures of Bernoulli labels is related to Gill, Kim, Bu and Bu, The Cost of Per-Task
Audit Caps for Estimating pass@k (2026), Theorem 1 and Appendix A. The log here has
fixed size and the marked coordinates can have different sampling probabilities.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability
open MeasureTheory Finset

variable {d j k n L : ℕ}

private def prefixMask (s : Fin j → Bool) (a : Fin k) : Bool :=
  if h : a.val < j then s ⟨a.val, h⟩ else false

private theorem prefixMask_nonempty (hj : j ≤ k) (s : Fin j → Bool) :
    (∃ a : Fin k, prefixMask s a = true) ↔ ∃ a, s a = true := by
  constructor
  · rintro ⟨a, ha⟩
    unfold prefixMask at ha
    split at ha
    · exact ⟨_, ha⟩
    · contradiction
  · rintro ⟨a, ha⟩
    exact ⟨a.castLE hj, by simpa [prefixMask, a.isLt] using ha⟩

private theorem prefixMask_overlap (hj : j ≤ k) (s t : Fin j → Bool) (c : Fin k → ℝ) :
    (∑ a, c a * (if prefixMask s a = true ∧ prefixMask t a = true then (1 : ℝ) else 0)) =
      ∑ a, c (a.castLE hj) * (if s a = true ∧ t a = true then (1 : ℝ) else 0) := by
  refine (Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ _
    (fun a ha => ?_) fun a => ?_).symm
  · have h : ¬ a.val < j := fun h => ha ⟨⟨a.val, h⟩, rfl⟩
    simp [prefixMask, h]
  · simp [prefixMask, a.isLt]

private theorem pushDifference (f : (Fin j → Bool) → (Fin k → Bool))
    (p q : (Fin j → Bool) → ℝ) (g : (Fin k → Bool) → ℝ) :
    (∑ s, (pushMass f p s - pushMass f q s) * g s) = ∑ s, (p s - q s) * g (f s) := by
  simp only [sub_mul, sum_sub_distrib, pushMass_integral]

private theorem prefixMask_gram (hj : j ≤ k) (c : Fin k → ℝ) (n : ℕ)
    (p q : (Fin j → Bool) → ℝ) :
    (∑ s, ∑ t, (pushMass prefixMask p s - pushMass prefixMask q s) *
      (pushMass prefixMask p t - pushMass prefixMask q t) *
      (1 + ∑ a, c a * (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) =
    (∑ s, ∑ t, (p s - q s) * (p t - q t) *
      (1 + ∑ a, c (a.castLE hj) * (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) := by
  simp only [mul_assoc, ← mul_sum, pushDifference, prefixMask_overlap hj]

private def HasMaskedPriors (c : Fin k → ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ p q : (Fin k → Bool) → ℝ, IsProbVec p ∧ IsProbVec q ∧
    (7 : ℝ) / 16 ≤ ∑ s, (p s - q s) * (if ∃ a, s a = true then 1 else 0) ∧
    (∑ s, ∑ t, (p s - q s) * (p t - q t) *
      (1 + ∑ a, c a * (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤ B ^ 2

private theorem masked_absent (a : Fin k) (c : Fin k → ℝ) (ha : c a = 0) (n : ℕ) (B : ℝ) :
    HasMaskedPriors c n B := by
  let u : Fin k → Bool := fun i => decide (i = a)
  let v : Fin k → Bool := fun _ => false
  have eval (f : (Fin k → Bool) → ℝ) :
      (∑ s, ((if s = u then (1 : ℝ) else 0) - (if s = v then 1 else 0)) * f s) =
        f u - f v := by
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  refine ⟨_, _, isProbVec_dirac u, isProbVec_dirac v, ?_, ?_⟩
  · have hu : ∃ i, u i = true := ⟨a, by simp [u]⟩
    have hv : ¬∃ i, v i = true := by simp [v]
    rw [eval]
    norm_num [hu, hv]
  · have hsum (t : Fin k → Bool) :
        (∑ i, c i * (if u i = true ∧ t i = true then (1 : ℝ) else 0)) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases h : i = a <;> simp [u, h, ha]
    simp only [mul_assoc, ← mul_sum, eval, hsum]
    simpa [v] using sq_nonneg B

private theorem masked_prefix [NeZero j] (hL : 1 ≤ L) (hlarge : 800 * L ^ 2 ≤ j)
    (hj : j ≤ k) (c : Fin k → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ a : Fin j, 0 ≤ c (a.castLE hj) ∧ c (a.castLE hj) ≤ b)
    (hn : n * b ≤ Real.log (1 + j / (1280000 * (L : ℝ) ^ 3))) :
    HasMaskedPriors c n (1 / Real.exp (L / 4)) := by
  obtain ⟨p, q, hp, hq, hgap, hg⟩ := common_policy_mixtures hL hlarge hb hn
  refine ⟨_, _, isProbVec_pushMass prefixMask hp, isProbVec_pushMass prefixMask hq, ?_, ?_⟩
  · rw [pushDifference]
    simpa only [prefixMask_nonempty hj] using hgap
  · rw [prefixMask_gram hj]
    exact (policy_overlap_mono (fun s => p s - q s) (fun a => c (a.castLE hj)) hb hc n).trans hg

private theorem cellNoise_sq {p z : ℝ} (hn : 0 < n) (hp : 0 < p) (hz : 0 ≤ z) :
    n * (4 * (cellNoise n p z / 2) ^ 2 * p) ≤ z := by
  have hnp : 0 < (n : ℝ) * p := by positivity
  have h : (cellNoise n p z) ^ 2 ≤ z / (n * p) := by
    rw [cellNoise, ite_eq_left hp]
    have hs := Real.sqrt_nonneg (z / (n * p))
    exact (pow_le_pow_left₀ (le_min zero_le_one hs) (min_le_right 1 _) 2).trans
      (Real.sq_sqrt (div_nonneg hz hnp.le)).le
  rw [le_div_iff₀ hnp] at h
  linarith

private theorem masked_rank (m : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i) (hmon : Monotone m)
    (hL : 1 ≤ L) (hn : 0 < n) (a : Fin k) :
    HasMaskedPriors
      (fun i => 4 * (prefixLower n L (a.val + 1) (m a) / 2) ^ 2 * m i)
      n (1 / Real.exp (L / 4)) := by
  by_cases hp : 0 < m a
  · by_cases hlarge : 800 * L ^ 2 ≤ a.val + 1
    · let z := Real.log (1 + (a.val + 1 : ℕ) / (1280000 * (L : ℝ) ^ 3))
      have hz : 0 ≤ z := Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity))
      unfold prefixLower
      rw [ite_eq_left hp, ite_eq_left hlarge]
      refine masked_prefix hL hlarge a.isLt _ (show 0 ≤ 4 * (cellNoise n (m a) z / 2) ^ 2 *
        m a by positivity) ?_ (cellNoise_sq hn hp hz)
      intro i
      have h : i.castLE a.isLt ≤ a := Nat.lt_succ_iff.mp i.isLt
      exact ⟨mul_nonneg (by positivity) (hm _),
        mul_le_mul_of_nonneg_left (hmon h) (by positivity)⟩
    · exact masked_absent a _ (by simp [prefixLower, hp, hlarge]) _ _
  · exact masked_absent a _ (by rw [le_antisymm (le_of_not_gt hp) (hm a)]; simp) _ _

/-- Choose the most difficult prefix in one row. If the prefix bound is zero,
the priors still separate the set indicator, but the reward perturbation is zero. -/
theorem heterogeneous_row_priors {K : Fin d → ℕ} [∀ x, NeZero (K x)]
    (μ : Measure (Σ x, Fin (K x))) (hs : MenuSorted μ) (hL : 1 ≤ L) (hn : 0 < n)
    (x : Fin d) :
    ∃ p q : (Fin (K x) → Bool) → ℝ, IsProbVec p ∧ IsProbVec q ∧
      (7 : ℝ) / 16 ≤ ∑ s, (p s - q s) * (if ∃ a, s a = true then 1 else 0) ∧
      (∑ s, ∑ t, (p s - q s) * (p t - q t) *
        (1 + ∑ a, (4 * (rowLower μ n L x / 2) ^ 2 * μ.real {⟨x, a⟩}) *
          (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
            (1 / Real.exp (L / 4)) ^ 2 := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : Fin (K x) => prefixLower n L (a.val + 1) (μ.real {⟨x, a⟩}))
  unfold rowLower
  rw [← ha]
  have hm := masked_rank (n := n) (L := L) (k := K x)
    (fun i : Fin (K x) => μ.real {⟨x, i⟩}) (fun _ => measureReal_nonneg) (hs x) hL hn a
  unfold HasMaskedPriors at hm
  exact hm

/-- Pick the lightest actions even if the given labels are in arbitrary order.
The permutation e lists the chosen actions first. Only the resulting bound on
the first j overlap coefficients is needed. -/
theorem permuted_prefix_priors [NeZero j] (hL : 1 ≤ L) (hlarge : 800 * L ^ 2 ≤ j)
    (hj : j ≤ k) (c : Fin k → ℝ) (e : Equiv.Perm (Fin k)) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ a : Fin j, 0 ≤ c (e (a.castLE hj)) ∧ c (e (a.castLE hj)) ≤ b)
    (hn : n * b ≤ Real.log (1 + j / (1280000 * (L : ℝ) ^ 3))) :
    ∃ p q : (Fin k → Bool) → ℝ, IsProbVec p ∧ IsProbVec q ∧
      (7 : ℝ) / 16 ≤ ∑ s, (p s - q s) * (if ∃ a, s a = true then 1 else 0) ∧
      (∑ s, ∑ t, (p s - q s) * (p t - q t) *
        (1 + ∑ a, c a * (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
          (1 / Real.exp (L / 4)) ^ 2 := by
  obtain ⟨p, q, hp, hq, hgap, hg⟩ := masked_prefix hL hlarge hj (c ∘ e) hb hc hn
  let f (s : Fin k → Bool) := s ∘ e.symm
  refine ⟨_, _, isProbVec_pushMass f hp, isProbVec_pushMass f hq, ?_, ?_⟩
  · have he (s : Fin k → Bool) : (∃ a, f s a = true) ↔ ∃ a, s a = true := by
      exact (e.symm.surjective.exists (p := fun a => s a = true)).symm
    rw [pushDifference]
    simpa only [he] using hgap
  · have he (s t : Fin k → Bool) :
        (∑ a, c a * (if f s a = true ∧ f t a = true then (1 : ℝ) else 0)) =
          ∑ a, (c ∘ e) a * (if s a = true ∧ t a = true then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp e (fun a => c a *
        (if f s a = true ∧ f t a = true then (1 : ℝ) else 0))]
      simp [f]
    simp only [mul_assoc, ← mul_sum, pushDifference, he]
    simpa only [mul_assoc, ← mul_sum] using hg

end BestPolicyValue.Causal.LogValue
