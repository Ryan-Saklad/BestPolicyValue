module

public import BestPolicyValue.Causal.LogValue.MenuRankRiskStatement
public import BestPolicyValue.Causal.LogValue.MenuRiskLimit
public import BestPolicyValue.Causal.LogValue.HeterogeneousLower

@[expose] public section

/-! # What a known logging law reveals about the best value

The action sets can differ by context. An arbitrary reporting kernel estimates
the optimum over all deterministic policies, with no requirement to identify one.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- Choosing a maximizing action in each context attains the unrestricted value. -/
theorem menuValuePolicies : MenuValuePolicies := by
  intro d k _ q hq κ _
  let f (x : Fin d) (a : Fin (k x)) := ∫ y, (y : ℝ) ∂κ ⟨x, a⟩
  let v (π : (x : Fin d) → Fin (k x)) := ∑ x, q x * f x (π x)
  choose π hπ using fun x => exists_eq_ciSup_of_finite (f := f x)
  have he : v π = menuValue q κ :=
    Finset.sum_congr rfl fun x _ => congrArg (fun r => q x * r) (hπ x)
  refine le_antisymm (he.ge.trans (le_ciSup (Set.finite_range v).bddAbove π)) ?_
  apply ciSup_le
  intro policy
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range (f x)).bddAbove (policy x)) (hq.1 x)

/-- Fixed-design minimax comparison, including the sufficient wide-rank condition. -/
theorem menuRankRisk : MenuRankRisk := by
  intro d n k _ hn μ _ hs q hq L hL hb
  refine ⟨?_, menuRisk_le_midpoint μ q hq hn, ?_⟩
  · refine le_iInf₂ fun T hT => ?_
    obtain ⟨κ, hκ, _, h⟩ := heterogeneousLower hn μ hs q hq L hL hb T
    exact le_iSup₂_of_le κ hκ h
  · intro ρ hρ hρ' S hw
    refine le_iInf₂ fun T hT => ?_
    obtain ⟨κ, hκ, _, h⟩ := heterogeneousWide hn μ hs q hq L hL hb hρ hρ' S hw T
    exact le_iSup₂_of_le κ hκ h

end BestPolicyValue.Causal.LogValue
