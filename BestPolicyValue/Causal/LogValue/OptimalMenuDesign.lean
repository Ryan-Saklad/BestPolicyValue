module

public import BestPolicyValue.Causal.LogValue.OptimalMenuDesignStatement
public import BestPolicyValue.Causal.LogValue.MenuDesignLower
public import BestPolicyValue.Causal.LogValue.MenuAllocation
public import BestPolicyValue.Causal.LogValue.HeterogeneousDesign

@[expose] public section

/-! # Logging for a scalar policy value

The same balance equation provides an explicit upper design and controls
the infimum over all fixed designs. Action probabilities may vanish.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory
open scoped ENNReal

/-- The clipped allocation controls optimal risk uniformly in finite samples
under the stated width condition. -/
theorem optimalMenuDesign : OptimalMenuDesign := by
  intro d n k _ hn q hq
  obtain ⟨hex, hb⟩ := menuAllocation (k := k) hn q hq
  refine ⟨hex, ?_⟩
  intro t ht
  obtain ⟨hm, hu, hl⟩ := hb t ht
  obtain ⟨μ, hμ, _, he, hlog⟩ := uniformMenuDesign (k := k) hn _ hm
  obtain ⟨T, hT, herror⟩ := hlog q hq
  have h0 : 0 ≤ menuExposure n k q (balancedMenuMass n k q t) := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (hq.1 x)
    unfold cellNoise
    split
    · exact le_min zero_le_one (Real.sqrt_nonneg _)
    · exact zero_le_one
  have hub : menuRisk μ q n ≤ ENNReal.ofReal (36 * (n * t ^ 3) ^ 2) := by
    refine iInf₂_le_of_le T hT ?_
    refine iSup₂_le fun κ hκ => ?_
    exact (herror κ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hu _) (by norm_num)))
  refine ⟨⟨μ, hμ, he, hub⟩, iInf₂_le_of_le μ hμ hub, ?_⟩
  intro L hL hbudget ρ hρ hρ' hw
  refine le_iInf₂ fun ν hν => le_iInf₂ fun S hS => ?_
  obtain ⟨κ, hκ, _, hr⟩ := menuDesignLower hn q hq L hL hbudget hρ hρ' hw ν S
  refine le_iSup₂_of_le κ hκ ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans hr
  have hi := hl (menuPopulation ν) (isProbVec_menuPopulation ν)
  have ht' := ht.1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi _) hρ.le) (by norm_num)

end BestPolicyValue.Causal.LogValue
