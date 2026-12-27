module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Statement: signed weights with vanishing polynomial moments -/

namespace BestPolicyValue.Statistics.RareCells

/-- **Signed weights with vanishing moments.** There is a number `c > 0` such that for all `1 ≤ j`
and `4 * j ≤ l` and for all `0 < α ≤ c * B * j ^ 2 / l ^ 2` there are finitely many points `v i`
between `α` and `B` and weights `ξ i` with `∑ |ξ i| ≤ 1` and `∑ ξ i ≥ 1 / 4` whose moments
`∑ ξ i * v i ^ s` vanish for `j ≤ s ≤ l`. -/
def VanishingMoments : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ j l : ℕ, 1 ≤ j → 4 * j ≤ l →
    ∀ α B : ℝ, 0 < α → α ≤ c * B * (j : ℝ) ^ 2 / (l : ℝ) ^ 2 →
      ∃ (m : ℕ) (v ξ : Fin m → ℝ), (∀ i, α ≤ v i ∧ v i ≤ B) ∧
        ∑ i, |ξ i| ≤ 1 ∧ 1 / 4 ≤ ∑ i, ξ i ∧
        ∀ s : ℕ, j ≤ s → s ≤ l → ∑ i, ξ i * v i ^ s = 0

end BestPolicyValue.Statistics.RareCells
