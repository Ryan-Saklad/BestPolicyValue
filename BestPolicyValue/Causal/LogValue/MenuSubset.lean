module

public import BestPolicyValue.Causal.LogValue.MenuSubsetStatement
public import BestPolicyValue.Causal.LogValue.MenuAllocation
public import BestPolicyValue.Causal.LogValue.HeterogeneousRanks
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

@[expose] public section

/-! # Exact optimization of a capped menu allocation

Each context can pay its full target weight, or the inverse square-root
cost of its assigned mass. Once a set of contexts is chosen for estimation,
the optimal positive masses are proportional to their cube-root loads.
This is the two-thirds rule familiar from treatment selection (Hu, Zhu,
Brunskill and Wager, arXiv:2403.01386, Theorem 2.1 and Lemma 2.3)
and active contextual bandits (Shahverdikondori, Etesami and Kiyavash,
arXiv:2605.20040, Lemma 3.3).
Here the loading incorporates a different menu size for each context.
Searching over all subsets also allows the bound to saturate. The result
optimizes the sampling bound. It makes no assertion of equality with a
minimax risk.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open Finset

variable {d n : ℕ} {k : Fin d → ℕ} {q m : Fin d → ℝ}

/-- A scale that converts proportional masses into the square-root cost of S. -/
theorem menuSubset_scale (hn : 0 < n) (S : Finset (Fin d))
    (h : 0 < ∑ x ∈ S, menuLoad (k x) (q x)) :
    let U := ∑ x ∈ S, menuLoad (k x) (q x)
    ∃ t : ℝ, 0 < t ∧ n * t ^ 3 = t * U ∧ Real.sqrt (U ^ 3 / n) = t * U := by
  let U := ∑ x ∈ S, menuLoad (k x) (q x)
  change 0 < U at h
  let t := Real.sqrt (U / n)
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht₂ : t ^ 2 = U / n := Real.sq_sqrt (by positivity)
  refine ⟨t, ht, ?_, ?_⟩
  · rw [pow_succ, ht₂, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
      mul_comm U t]
  · change Real.sqrt (U ^ 3 / n) = t * U
    rw [← Real.sqrt_sq (mul_nonneg ht.le h.le)]
    congr 1
    rw [mul_pow, ht₂]
    ring

/-- The subset construction is a probability vector even for zero total load. -/
theorem isProbVec_menuSubsetMass (k : Fin d → ℕ) [∀ x, NeZero (k x)]
    (hq : IsProbVec q) (S : Finset (Fin d)) :
    IsProbVec (menuSubsetMass k q S) := by
  let U := ∑ x ∈ S, menuLoad (k x) (q x)
  have hu : 0 ≤ U := sum_nonneg fun x _ => load_nonneg (NeZero.pos (k x)) (q x)
  change IsProbVec (fun x => if U = 0 then q x else
    if x ∈ S then menuLoad (k x) (q x) / U else 0)
  by_cases h : U = 0
  · simp only [ite_eq_left h]
    exact hq
  simp only [ite_eq_right h]
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only
    split
    · exact div_nonneg (load_nonneg (NeZero.pos (k x)) (q x)) hu
    · exact le_rfl
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self h

/-- Allocating all mass in proportion to the loads on S costs at most
the subset expression. Clipping can only improve the chosen actions. -/
theorem menuExposure_le_subsetCost (k : Fin d → ℕ) [∀ x, NeZero (k x)]
    (hn : 0 < n) (hq : IsProbVec q) (S : Finset (Fin d)) :
    menuExposure n k q (menuSubsetMass k q S) ≤ menuSubsetCost n k q S := by
  let U := ∑ x ∈ S, menuLoad (k x) (q x)
  let y := fun x => q x *
    cellNoise n (menuSubsetMass k q S x / k x) (1 + Real.log (k x))
  have hcap (x) : y x ≤ q x := by
    apply mul_le_of_le_one_right (hq.nonneg x)
    unfold cellNoise
    split
    · exact min_le_left _ _
    · exact le_rfl
  change (∑ x, y x) ≤ (∑ x ∈ Sᶜ, q x) + Real.sqrt (U ^ 3 / n)
  rw [← sum_compl_add_sum S]
  refine add_le_add (sum_le_sum fun x _ => hcap x) ?_
  have hu : 0 ≤ U := sum_nonneg fun x _ => load_nonneg (NeZero.pos (k x)) (q x)
  rcases hu.eq_or_lt with hz | hU
  · have low : ∑ x ∈ S, y x ≤ U :=
      sum_le_sum fun x _ => (hcap x).trans
        (le_load (NeZero.pos (k x)) (hq.nonneg x) (hq.le_one x))
    exact low.trans (hz.ge.trans (Real.sqrt_nonneg _))
  obtain ⟨t, ht, ht₃, hs⟩ := menuSubset_scale (k := k) (q := q) hn S hU
  have h₃ : n * t ^ 3 = t * U := ht₃
  have hs' : Real.sqrt (U ^ 3 / n) = t * U := hs
  rw [hs']
  change (∑ x ∈ S, y x) ≤ t * ∑ x ∈ S, menuLoad (k x) (q x)
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hj := NeZero.pos (k x)
  have halloc : min (q x) (t * menuLoad (k x) (q x)) / (n * t ^ 3) / k x ≤
      menuSubsetMass k q S x / k x := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    change _ ≤ if U = 0 then q x else if x ∈ S then menuLoad (k x) (q x) / U else 0
    rw [ite_eq_right hU.ne', ite_eq_left hx, h₃]
    refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_left
    (cellNoise_rank_mono halloc (menu_log_pos hj).le le_rfl) (hq.nonneg x)).trans
      ((balance_row_upper hn hj (hq.nonneg x) ht).trans (min_le_right _ _))


/-- For any allocation, choose the rows whose cell cost is strictly
below the cap. The uncapped tangent inequality on these rows controls
the total load using only the unit budget constraint. -/
theorem exists_subsetCost_le_exposure (k : Fin d → ℕ) [∀ x, NeZero (k x)]
    (hn : 0 < n) (hq : IsProbVec q) (hm : IsProbVec m) :
    ∃ S, menuSubsetCost n k q S ≤ menuExposure n k q m ∧
      ∀ x, x ∈ S ↔ q x * cellNoise n (m x / k x) (1 + Real.log (k x)) < q x := by
  let y := fun x => q x * cellNoise n (m x / k x) (1 + Real.log (k x))
  let S := univ.filter fun x => y x < q x
  let U := ∑ x ∈ S, menuLoad (k x) (q x)
  have hy (x) : 0 ≤ y x := by
    apply mul_nonneg (hq.nonneg x)
    unfold cellNoise
    split
    · exact le_min zero_le_one (Real.sqrt_nonneg _)
    · exact zero_le_one
  refine ⟨S, ?_, fun x => by simp [S, y]⟩
  change (∑ x ∈ Sᶜ, q x) + Real.sqrt (U ^ 3 / n) ≤ ∑ x, y x
  rw [← sum_compl_add_sum S y]
  refine add_le_add (sum_le_sum fun x hx => ?_) ?_
  · exact le_of_not_gt fun h => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ x, h⟩)
  have hu : 0 ≤ U := sum_nonneg fun x _ => load_nonneg (NeZero.pos (k x)) (q x)
  rcases hu.eq_or_lt with hz | hU
  · rw [← hz]
    simpa using sum_nonneg (s := S) (fun x _ => hy x)
  obtain ⟨t, ht, ht₃, hs⟩ := menuSubset_scale (k := k) (q := q) hn S hU
  have h₃ : n * t ^ 3 = t * U := ht₃
  have hs' : Real.sqrt (U ^ 3 / n) = t * U := hs
  let u := 3 / 2 * t
  have hu' : 0 < u := by dsimp only [u]; positivity
  have tangent (x) (hx : x ∈ S) :
      u * menuLoad (k x) (q x) ≤ y x + 4 / 27 * (n * u ^ 3) * m x := by
    have hj := NeZero.pos (k x)
    have hstrict : y x < q x := (mem_filter.mp hx).2
    have hq' := (hy x).trans_lt hstrict
    have hm' : 0 < m x := by
      rcases (hm.nonneg x).eq_or_lt with he | he
      · dsimp only [y] at hstrict
        rw [← he, zero_div, cellNoise, ite_eq_right (lt_irrefl _), mul_one] at hstrict
        exact (lt_irrefl _ hstrict).elim
      · exact he
    have raw : y x = q x * Real.sqrt ((1 + Real.log (k x)) / (n * (m x / k x))) := by
      dsimp only [y] at hstrict ⊢
      rw [cellNoise, ite_eq_left (by positivity),
        mul_min_of_nonneg _ _ (hq.nonneg x), mul_one] at hstrict ⊢
      exact min_eq_right (le_of_not_ge fun h => hstrict.ne (min_eq_left h))
    rw [raw]
    exact uncapped_balance_row_lower hn hj hq' hm' hu'
  have tall : u * U ≤
      (∑ x ∈ S, y x) + 4 / 27 * (n * u ^ 3) * ∑ x ∈ S, m x := by
    dsimp only [U]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum tangent
  have budget : ∑ x ∈ S, m x ≤ 1 :=
    (sum_le_univ_sum_of_nonneg hm.nonneg).trans hm.sum_eq_one.le
  have last := tall.trans (add_le_add le_rfl
    (mul_le_of_le_one_right (by positivity) budget))
  rw [hs']
  dsimp only [u] at last
  linarith only [last, h₃]

/-- A minimum-cost subset exists, and the corresponding proportional
allocation attains the optimum over the whole probability simplex. -/
theorem menuSubsetMinimizer : MenuSubsetMinimizer := by
  intro d n k hk hn q hq
  obtain ⟨S, _, least⟩ := univ.exists_min_image (menuSubsetCost n k q) univ_nonempty
  have high := menuExposure_le_subsetCost k hn hq S
  have low (m) (hm : IsProbVec m) : menuSubsetCost n k q S ≤ menuExposure n k q m := by
    obtain ⟨R, hR, _⟩ := exists_subsetCost_le_exposure k hn hq hm
    exact (least R (mem_univ _)).trans hR
  have hs := isProbVec_menuSubsetMass k hq S
  exact ⟨S, hs, le_antisymm high (low _ hs), fun R => least R (mem_univ _),
    fun m hm => high.trans (low m hm)⟩

/-- The optimum over the continuous design simplex is a finite minimum. -/
theorem menuSubsetOptimum : MenuSubsetOptimum := by
  intro d n k hk hn q hq
  obtain ⟨S, hS, eq, least, optimal⟩ := menuSubsetMinimizer (k := k) hn q hq
  let f := fun m : {m : Fin d → ℝ // IsProbVec m} => menuExposure n k q m.1
  have hleft : IsLeast (Set.range f) (menuExposure n k q (menuSubsetMass k q S)) := by
    refine ⟨⟨⟨menuSubsetMass k q S, hS⟩, rfl⟩, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact optimal m.1 m.2
  have hright : IsLeast (Set.range (menuSubsetCost n k q)) (menuSubsetCost n k q S) := by
    refine ⟨⟨S, rfl⟩, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact least R
  exact hleft.csInf_eq.trans (eq.trans hright.csInf_eq.symm)

/-- With equal menu sizes, the rearrangement inequality lets the largest
sampling masses go to the largest target weights. The uncapped rows
then form an initial segment. -/
theorem menuPrefixOptimum : MenuPrefixOptimum := by
  intro d n K hK hn q hq hdec
  let k := fun _ : Fin d => K
  let P := fun j : Fin (d + 1) => univ.filter (fun x : Fin d => x.val < j.val)
  let C := menuSubsetCost n k q
  obtain ⟨S, hs, heq, hmin, _⟩ := menuSubsetMinimizer (k := k) hn q hq
  let m := menuSubsetMass k q S
  let σ := Tuple.sortDesc m
  let r := fun x => cellNoise n (m (σ x) / K) (1 + Real.log K)
  have hr : Monotone r := by
    intro i j hij
    have hs' : m (σ j) ≤ m (σ i) := Tuple.antitone_sortDesc m hij
    exact cellNoise_rank_mono (div_le_div_of_nonneg_right hs' (by positivity))
      (menu_log_pos (NeZero.pos K)).le le_rfl
  have hsort : menuExposure n k q (m ∘ σ) ≤ menuExposure n k q m := by
    have bound := (hdec.antivary hr).sum_mul_le_sum_mul_comp_perm (σ := σ.symm)
    simpa only [menuExposure, r, k, Function.comp_apply, Equiv.apply_symm_apply] using bound
  obtain ⟨R, hc, active⟩ := exists_subsetCost_le_exposure k hn hq (hs.comp_equiv σ)
  have down {i j : Fin d} (hij : i ≤ j) (hj : j ∈ R) : i ∈ R := by
    have hh : q j * r j < q j := (active j).mp hj
    have hpos : 0 < q j := by
      by_contra! h
      have eq := le_antisymm h (hq.nonneg j)
      simp [eq] at hh
    have hlt : r j < 1 := by
      by_contra! h
      exact (not_le_of_gt hh) (le_mul_of_one_le_right hpos.le h)
    exact (active i).mpr
      (mul_lt_of_lt_one_right (hpos.trans_le (hdec hij)) ((hr hij).trans_lt hlt))
  let j : Fin (d + 1) := ⟨R.card, Nat.lt_succ_of_le (by simpa using card_le_univ R)⟩
  have hj : P j = R := by
    ext i
    change i ∈ univ.filter (fun x : Fin d => x.val < R.card) ↔ i ∈ R
    rw [mem_filter, and_iff_right (mem_univ i)]
    constructor
    · intro hi
      by_contra h
      have hsub : R ⊆ Iio i := fun a ha =>
        mem_Iio.mpr (lt_of_not_ge fun hia => h (down hia ha))
      have hcard := card_le_card hsub
      rw [Fin.card_Iio] at hcard
      exact not_lt_of_ge hcard hi
    · intro hi
      have hsub : Iic i ⊆ R := fun a ha => down (mem_Iic.mp ha) hi
      have hcard := card_le_card hsub
      rw [Fin.card_Iic] at hcard
      exact hcard
  rw [menuSubsetOptimum (k := k) hn q hq]
  change (⨅ S, C S) = ⨅ j, C (P j)
  refine le_antisymm (le_ciInf fun i => ciInf_le (Set.finite_range C).bddBelow (P i))
    (le_ciInf fun A => ?_)
  refine le_trans (ciInf_le (Set.finite_range (fun i => C (P i))).bddBelow j) ?_
  rw [hj]
  exact hc.trans (hsort.trans (heq.le.trans (hmin A)))

end BestPolicyValue.Causal.LogValue
