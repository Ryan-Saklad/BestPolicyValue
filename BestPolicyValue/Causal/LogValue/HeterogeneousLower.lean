module

public import BestPolicyValue.Causal.LogValue.HeterogeneousComparison
public import BestPolicyValue.Causal.LogValue.HeterogeneousHybrid
public import BestPolicyValue.Causal.LogValue.PrefixMixtures

@[expose] public section

/-! # Risk lower bound for the value of the best policy under a known logging design

Each context can hide improvements of a different size. The testing costs add
over contexts, while the target averages the changes in value under a population q
that can be unrelated to the logging frequencies.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- The most difficult prefixes can be chosen separately for each row
and made difficult to detect simultaneously. -/
theorem heterogeneousLower : HeterogeneousLower := by
  intro d n k _ hn μ _ hs q hq L hL hb T _
  choose p r hp hr hgap hgram using fun x => heterogeneous_row_priors μ hs (hL x) hn x
  have hM (x) : 0 ≤ rowLower μ n (L x) x / 2 ∧ rowLower μ n (L x) x / 2 ≤ 1 / 2 := by
    obtain ⟨h, h'⟩ := rowLower_bounds μ n (L x) x
    exact ⟨by positivity, div_le_div_of_nonneg_right h' (by norm_num)⟩
  obtain ⟨κ, hκ, hbin, h⟩ := hetero_hybrid_risk μ q hq (fun x => rowLower μ n (L x) x / 2)
    (fun x => 1 / Real.exp (L x / 4)) hM (fun _ => by positivity) hb p r hp hr hgap hgram T
  refine ⟨κ, hκ, hbin, ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact le_of_eq (by ring)

/-- A qualifying subset of contexts already forces a squared-error loss on
the scale of its total contribution to the sorted upper bound. -/
theorem heterogeneousWide : HeterogeneousWide := by
  intro d n k _ hn μ _ hs q hq L hL hb ρ hρ hρ' S hw T _
  obtain ⟨κ, hκ, hbin, h⟩ := heterogeneousLower hn μ hs q hq L hL hb T
  exact ⟨κ, hκ, hbin, (ENNReal.ofReal_le_ofReal (wideMenu_subset q hq L hL hρ hρ' S hw)).trans h⟩

end BestPolicyValue.Causal.LogValue
