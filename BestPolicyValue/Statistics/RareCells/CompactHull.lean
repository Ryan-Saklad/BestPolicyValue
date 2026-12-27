module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

@[expose] public section

/-! # The convex hull of a compact set in a space of finite dimension is compact -/

namespace BestPolicyValue.Statistics.RareCells

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

private theorem exists_compact_of_card {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ C : Set E, IsCompact C ∧ C ⊆ convexHull ℝ K ∧
      ∀ t : Finset E, t.card ≤ n → (t : Set E) ⊆ K → convexHull ℝ (t : Set E) ⊆ C := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, isCompact_empty, Set.empty_subset _, fun t ht _ => ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 ht)]
    simp
  | succ n ih =>
    obtain ⟨C, hC, hCK, hsub⟩ := ih
    let g : ℝ × E × E → E := fun p => (1 - p.1) • p.2.1 + p.1 • p.2.2
    have hg : Continuous g := by fun_prop
    refine ⟨K ∪ g '' (Set.Icc 0 1 ×ˢ K ×ˢ C),
      hK.union ((isCompact_Icc.prod (hK.prod hC)).image hg), ?_, fun t ht htK => ?_⟩
    · rintro x (hx | ⟨⟨s, y, z⟩, ⟨hs, hy, hz⟩, rfl⟩)
      · exact subset_convexHull ℝ K hx
      · exact convex_convexHull ℝ K (subset_convexHull ℝ K hy) (hCK hz)
          (by linarith [hs.2]) hs.1 (by ring)
    · rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · rw [← Finset.insert_erase hx, Finset.coe_insert]
        have hxK : x ∈ K := htK hx
        have ht' : ((t.erase x : Finset E) : Set E) ⊆ K :=
          fun y hy => htK (Finset.mem_of_mem_erase hy)
        have hcard : (t.erase x).card ≤ n := by
          rw [Finset.card_erase_of_mem hx]
          omega
        rcases (t.erase x).eq_empty_or_nonempty with h0 | h0
        · rw [h0]
          intro y hy
          simp only [Finset.coe_empty, insert_empty_eq, convexHull_singleton,
            Set.mem_singleton_iff] at hy
          exact Or.inl (hy ▸ hxK)
        · rw [convexHull_insert (by exact_mod_cast h0)]
          intro y hy
          obtain ⟨a, ha, b, hb, hy⟩ := mem_convexJoin.1 hy
          rw [Set.mem_singleton_iff] at ha
          rw [segment_eq_image] at hy
          obtain ⟨s, hs, rfl⟩ := hy
          exact Or.inr ⟨(s, a, b), ⟨hs, ha ▸ hxK, hsub _ hcard ht' hb⟩, rfl⟩

/-- **The convex hull of a compact set in a space of finite dimension is compact.** -/
theorem isCompact_convexHull [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  obtain ⟨C, hC, hCK, hsub⟩ := exists_compact_of_card hK (finrank ℝ E + 1)
  suffices h : convexHull ℝ K = C by rwa [h]
  refine Set.Subset.antisymm ?_ hCK
  rw [convexHull_eq_union]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, htK, hind, hx⟩ := hx
  refine hsub t ?_ htK hx
  have := hind.card_le_finrank_succ
  rw [Fintype.card_coe] at this
  exact this.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

end BestPolicyValue.Statistics.RareCells
