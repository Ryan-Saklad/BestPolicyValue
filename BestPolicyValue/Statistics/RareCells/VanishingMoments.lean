module

public import BestPolicyValue.Statistics.RareCells.VanishingMomentsStatement
public import BestPolicyValue.Statistics.RareCells.ChebyshevGrowth
public import BestPolicyValue.Statistics.RareCells.CompactHull
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

/-! # Signed weights whose moments of the orders `j, …, l` vanish

A polynomial with value one and vanishing derivatives of the orders `1, …, j - 1` at zero cannot be
small on `[α, 1]` if `α` is at most a small multiple of `j ^ 2 / l ^ 2`, where `l` bounds its
degree.
Separation of convex sets turns this into the existence of the signed weights.
-/

namespace BestPolicyValue.Statistics.RareCells

open Polynomial Real
open Polynomial.Chebyshev (T T_real_cosh degree_T)

private theorem exp_le_two_pow {j : ℕ} {x : ℝ} (hx : x ≤ 2 / 3 * j) : exp x ≤ 2 ^ j := by
  have : (2 : ℝ) ^ j = exp (j * log 2) := by
    rw [mul_comm, exp_mul, exp_log two_pos, rpow_natCast]
  rw [this]
  apply exp_le_exp.2
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- **A polynomial that starts flat at height one stays away from zero.** Let `P` have degree at
most `l`, value one at zero and vanishing coefficients of the orders `1, …, j - 1`. If
`100 * α * l ^ 2 ≤ j ^ 2`, then `|P|` exceeds any `ε < 1 / 2` somewhere on `[α, 1]`. -/
theorem half_le_of_bounded {j l : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) {α ε : ℝ} (hα : 0 < α)
    (small : 100 * α * (l : ℝ) ^ 2 ≤ (j : ℝ) ^ 2) {P : ℝ[X]} (deg : P.natDegree ≤ l)
    (one : P.coeff 0 = 1) (flat : ∀ s, 1 ≤ s → s < j → P.coeff s = 0) (hε : 0 < ε)
    (bound : ∀ x ∈ Set.Icc α 1, |P.eval x| ≤ ε) : 1 / 2 ≤ ε := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl' : (j : ℝ) ≤ l := by exact_mod_cast hjl
  have hl0 : (0 : ℝ) < l := by linarith
  have hα1 : α ≤ 1 / 100 := by
    by_contra h
    push Not at h
    have h1 : (j : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by gcongr
    have h2 : (l : ℝ) ^ 2 < 100 * α * (l : ℝ) ^ 2 := by
      have : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have h1α : 0 < 1 - α := by linarith
  -- the affine change of variables with `-1 ↦ 1`, `1 ↦ α` and `y ↦ 0`
  set r : ℝ := -((1 - α) / 2) with hr
  set y : ℝ := (1 + α) / (1 - α) with hy
  have hr0 : r ≠ 0 := by rw [hr]; exact neg_ne_zero.2 (by positivity)
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ h1α]; linarith
  let Q : ℝ[X] := P.comp (C r * X + C ((1 + α) / 2))
  have hdeg : Q.degree ≤ l := by
    refine degree_le_of_natDegree_le (natDegree_comp_le.trans ?_)
    calc P.natDegree * _ ≤ l * 1 := Nat.mul_le_mul deg natDegree_linear_le
      _ = l := mul_one l
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ ε := by
    intro x hx
    simp only [Q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    apply bound
    rw [hr]
    constructor <;> nlinarith [hx.1, hx.2]
  have hroot : r * y + (1 + α) / 2 = 0 := by
    rw [hr, hy]
    field_simp
    ring
  have htaylor : taylor y Q = P.comp (C r * X) := by
    simp only [taylor_apply, Q, comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp, mul_add]
    rw [add_assoc, ← C_mul, ← C_add, hroot, C_0, add_zero]
  have hcoeff (k : ℕ) : (taylor y Q).coeff k = P.coeff k * r ^ k := by
    rw [htaylor, comp_C_mul_X_coeff]
  -- the Taylor series of `Q` at `y`, evaluated at the point `1`
  set h : ℝ := y - 1 with hh
  have hh0 : 0 ≤ h := by linarith
  have hh4 : h ≤ 4 * α := by
    rw [hh, hy, div_sub_one h1α.ne', div_le_iff₀ h1α]
    nlinarith
  let a (k : ℕ) : ℝ := (taylor y (T ℝ l)).coeff k
  have ha (k : ℕ) : 0 ≤ a k := coeff_taylor_T_nonneg l hy1 k
  have hQa (k : ℕ) : |(taylor y Q).coeff k| ≤ ε * a k := abs_coeff_taylor_le hε hdeg hbound hy1 k
  have hsumQ : Q.eval 1 = 1 + ∑ k ∈ Finset.Ico 1 (l + 1), (taylor y Q).coeff k * (-h) ^ k := by
    have h1 : Q.eval 1 = (taylor y Q).eval (-h) := by
      rw [taylor_eval, hh]
      congr 1
      ring
    rw [h1, eval_eq_sum_range' (n := l + 1), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos l), hcoeff 0, one]
    · simp
    · rw [natDegree_taylor]
      exact Nat.lt_succ_of_le (natDegree_le_of_degree_le hdeg)
  have hsumT : ∑ k ∈ Finset.range (l + 1), a k * (4 * h) ^ k = (T ℝ l).eval (1 + 5 * h) := by
    have h1 : (T ℝ l).eval (1 + 5 * h) = (taylor y (T ℝ l)).eval (4 * h) := by
      rw [taylor_eval, hh]
      congr 1
      ring
    rw [h1, eval_eq_sum_range' (n := l + 1)]
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le (natDegree_le_of_degree_le (degree_T ℝ l).le)
  have hT : (T ℝ l).eval (1 + 5 * h) ≤ 2 ^ j := by
    refine (eval_T_one_add_le l (by positivity)).trans (exp_le_two_pow ?_)
    have h1 : √(2 * (5 * h)) ≤ 2 / 3 * j / l := by
      rw [sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      calc 2 * (5 * h) * (l : ℝ) ^ 2 ≤ 2 * (5 * (4 * α)) * (l : ℝ) ^ 2 := by gcongr
        _ = 2 / 5 * (100 * α * (l : ℝ) ^ 2) := by ring
        _ ≤ 2 / 5 * (j : ℝ) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (j : ℝ)]
    calc (l : ℝ) * √(2 * (5 * h)) ≤ l * (2 / 3 * j / l) := by gcongr
      _ = _ := by field_simp
  have hterm : ∀ k ∈ Finset.Ico 1 (l + 1),
      |(taylor y Q).coeff k * (-h) ^ k| ≤ ε * ((1 / 4) ^ j * (a k * (4 * h) ^ k)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_cases hkj : k < j
    · rw [hcoeff, flat k hk.1 hkj, zero_mul, zero_mul, abs_zero]
      have := ha k
      positivity
    · push Not at hkj
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hh0]
      calc _ ≤ ε * a k * h ^ k := by gcongr; exact hQa k
        _ = ε * ((1 / 4) ^ k * (a k * (4 * h) ^ k)) := by
          rw [mul_pow, one_div, inv_pow]
          field_simp
        _ ≤ _ := by
          have := ha k
          gcongr ε * (?_ * _)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj
  have hrest : |∑ k ∈ Finset.Ico 1 (l + 1), (taylor y Q).coeff k * (-h) ^ k| ≤ ε / 2 := by
    calc _ ≤ ∑ k ∈ Finset.Ico 1 (l + 1), ε * ((1 / 4) ^ j * (a k * (4 * h) ^ k)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ ∑ k ∈ Finset.range (l + 1), ε * ((1 / 4) ^ j * (a k * (4 * h) ^ k)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
            exact hk.2
          · intro k _ _
            have := ha k
            positivity
      _ = ε * ((1 / 4) ^ j * (T ℝ l).eval (1 + 5 * h)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsumT]
      _ ≤ ε * ((1 / 4) ^ j * 2 ^ j) := by gcongr
      _ = ε * (1 / 2) ^ j := by rw [← mul_pow]; norm_num
      _ ≤ ε * (1 / 2) ^ 1 := by
          gcongr ε * ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = ε / 2 := by ring
  have hQ1 : |Q.eval 1| ≤ ε := hbound 1 (by norm_num)
  rw [hsumQ] at hQ1
  have h1 := (abs_le.1 hQ1).2
  have h2 := (abs_le.1 hrest).1
  linarith

/-- **Signed weights on the unit interval.** The sum of the weights is half the sum of their
absolute values. -/
theorem exists_signed_weights {j l : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) {α : ℝ} (hα : 0 < α)
    (small : 100 * α * (l : ℝ) ^ 2 ≤ (j : ℝ) ^ 2) :
    ∃ (m : ℕ) (v ξ : Fin m → ℝ), (∀ i, α ≤ v i ∧ v i ≤ 1) ∧ ∑ i, |ξ i| = 1 ∧ ∑ i, ξ i = 1 / 2 ∧
      ∀ s : ℕ, j ≤ s → s ≤ l → ∑ i, ξ i * v i ^ s = 0 := by
  classical
  let φ (v : ℝ) (s : Fin (l + 1)) : ℝ :=
    if s.val = 0 then 1 else if s.val < j then 0 else v ^ s.val
  have hφ : Continuous φ := by
    refine continuous_pi fun s => ?_
    by_cases h0 : s.val = 0
    · simp only [φ, h0, ite_true]; exact continuous_const
    · by_cases h1 : s.val < j
      · simp only [φ, h0, h1, ite_true, ite_false]; exact continuous_const
      · simp only [φ, h0, h1, ite_false]; exact continuous_pow _
  let K : Set (Fin (l + 1) → ℝ) :=
    (fun p : ℝ × ℝ => p.1 • φ p.2) '' ({1, -1} ×ˢ Set.Icc α 1)
  have hK : IsCompact K := by
    refine IsCompact.image ?_ (by fun_prop)
    exact ((Set.toFinite _).isCompact).prod isCompact_Icc
  let e : Fin (l + 1) → ℝ := fun s => if s.val = 0 then 1 / 2 else 0
  have hmem : e ∈ convexHull ℝ K := by
    by_contra hnot
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
      (isCompact_convexHull hK).isClosed hnot
    let c (s : Fin (l + 1)) : ℝ := f (Pi.single s 1)
    have hfc (x : Fin (l + 1) → ℝ) : f x = ∑ s, c s * x s := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (Pi.single s (x s) : Fin (l + 1) → ℝ) = x s • Pi.single s 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    have hfe : f e = c 0 / 2 := by
      rw [hfc, Finset.sum_eq_single 0]
      · simp only [e, Fin.val_zero, ite_true]; ring
      · intro s _ hs
        have : s.val ≠ 0 := fun h => hs (Fin.ext h)
        simp only [e, this, ite_false, mul_zero]
      · simp
    have hmemK (σ v : ℝ) (hσ : σ = 1 ∨ σ = -1) (hv : v ∈ Set.Icc α 1) : σ * f (φ v) < u := by
      have := hf (σ • φ v) (subset_convexHull ℝ K ⟨(σ, v), ⟨by simpa using hσ, hv⟩, rfl⟩)
      rwa [map_smul, smul_eq_mul] at this
    have hα1 : α ≤ 1 := by
      by_contra h
      push Not at h
      have h1 : (j : ℝ) ≤ l := by exact_mod_cast hjl
      have h2 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_le_mul h1 h1 (by linarith) (by linarith)]
    have hu0 : 0 < u := by
      have h1 := hmemK 1 1 (Or.inl rfl) ⟨hα1, le_rfl⟩
      have h2 := hmemK (-1) 1 (Or.inr rfl) ⟨hα1, le_rfl⟩
      linarith
    have hc0 : 0 < c 0 := by rw [hfe] at hu; linarith
    let P : ℝ[X] := ∑ s : Fin (l + 1), C (c s / c 0 *
      if s.val = 0 then 1 else if s.val < j then 0 else 1) * X ^ s.val
    have hPcoeff (s : ℕ) (hs : s < l + 1) : P.coeff s = c ⟨s, hs⟩ / c 0 *
        if s = 0 then 1 else if s < j then 0 else 1 := by
      simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro t _ ht
        have : s ≠ t.val := fun h => ht (Fin.ext h.symm)
        simp only [this, ite_false, mul_zero]
      · simp
    have hPeval (v : ℝ) : P.eval v = f (φ v) / c 0 := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [hfc, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h0 : s.val = 0
      · simp only [φ, h0, ite_true, pow_zero]; ring
      · by_cases h1 : s.val < j
        · simp only [φ, h0, h1, ite_true, ite_false]; ring
        · simp only [φ, h0, h1, ite_false]; ring
    have hdeg : P.natDegree ≤ l := by
      refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 s.isLt)
    have key := half_le_of_bounded (ε := u / c 0) hj hjl hα small hdeg
      (by rw [hPcoeff 0 (Nat.succ_pos l)]; simp only [ite_true, mul_one]; exact div_self hc0.ne')
      (fun s hs hsj => by
        rw [hPcoeff s (by omega)]
        have : s ≠ 0 := by omega
        simp only [this, hsj, ite_true, ite_false, mul_zero])
      (by positivity)
      (fun v hv => by
        rw [hPeval, abs_div, abs_of_pos hc0]
        gcongr
        rw [abs_le]
        have h1 := hmemK 1 v (Or.inl rfl) hv
        have h2 := hmemK (-1) v (Or.inr rfl) hv
        constructor <;> linarith)
    rw [hfe] at hu
    rw [div_le_div_iff₀ two_pos hc0] at key
    linarith
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hmem
  choose p hp hpz using hz
  have hsign (i : ι) : (p i).1 = 1 ∨ (p i).1 = -1 := by simpa using (hp i).1
  have habs (i : ι) : |(p i).1| = 1 := by rcases hsign i with h | h <;> simp [h]
  have hcoord (s : Fin (l + 1)) : ∑ i, w i * (p i).1 * φ (p i).2 s = e s := by
    rw [← hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpz i]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let ε := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => (p (ε.symm i)).2,
    fun i => w (ε.symm i) * (p (ε.symm i)).1, fun i => (hp (ε.symm i)).2, ?_, ?_, ?_⟩
  · rw [ε.symm.sum_comp (fun i => |w i * (p i).1|), ← hw1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, habs, mul_one, abs_of_nonneg (hw0 i)]
  · rw [ε.symm.sum_comp (fun i => w i * (p i).1)]
    have := hcoord 0
    simpa [φ, e] using this
  · intro s hjs hsl
    rw [ε.symm.sum_comp (fun i => w i * (p i).1 * (p i).2 ^ s)]
    have := hcoord ⟨s, Nat.lt_succ_of_le hsl⟩
    have h0 : s ≠ 0 := by omega
    have h1 : ¬ s < j := by omega
    simpa only [φ, e, h0, h1, ite_false] using this

/-- **Signed weights with vanishing moments** exist at every degree, with the constant `1 / 100`. -/
theorem vanishingMoments : VanishingMoments := by
  refine ⟨1 / 100, by norm_num, fun j l hj hl α B hα hB => ?_⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl0 : (0 : ℝ) < l := by
    have : 0 < l := by omega
    exact_mod_cast this
  have hB0 : 0 < B := by
    by_contra h
    push Not at h
    have : 1 / 100 * B * (j : ℝ) ^ 2 / (l : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
    linarith
  obtain ⟨m, v, ξ, hv, habs, hsum, hmom⟩ := exists_signed_weights (α := α / B) hj
    (show j ≤ l by omega) (by positivity) (by
      rw [le_div_iff₀ (by positivity)] at hB
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hB0]
      linarith)
  refine ⟨m, fun i => B * v i, ξ, fun i => ⟨?_, ?_⟩, habs.le, by rw [hsum]; norm_num, ?_⟩
  · have := (hv i).1
    rw [div_le_iff₀ hB0] at this
    linarith
  · have := (hv i).2
    nlinarith
  · intro s hjs hsl
    have h : ∑ i, ξ i * (B * v i) ^ s = B ^ s * ∑ i, ξ i * v i ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]
      ring
    rw [h, hmom s hjs hsl, mul_zero]

end BestPolicyValue.Statistics.RareCells
