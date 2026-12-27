module

public import BestPolicyValue.Causal.LogValue.MenuSubsetRiskStatement
public import BestPolicyValue.Causal.LogValue.MenuSubset
public import BestPolicyValue.Causal.LogValue.MenuDesignLower
public import BestPolicyValue.Causal.LogValue.HeterogeneousDesign

@[expose] public section

/-! # From the exact capped allocation to minimax policy value estimation

Any candidate subset can be used directly in a logging design. The converse
covers every independent logging design, even when its action probabilities
within a context vary or some context probabilities are zero.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory
open scoped ENNReal

/-- The subset optimum gives both an achievable upper bound for every
menu size and a minimax lower bound in the wide-menu regime. -/
theorem menuSubsetRisk : MenuSubsetRisk := by
  intro d n k hk hn q hq
  have nonneg (m : Fin d → ℝ) : 0 ≤ menuExposure n k q m := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hq.nonneg x) ?_
    unfold cellNoise
    split
    · exact le_min zero_le_one (Real.sqrt_nonneg _)
    · exact zero_le_one
  have upper (S : Finset (Fin d)) :
      ∃ μ : Measure (Σ x, Fin (k x)), IsProbabilityMeasure μ ∧
        (∀ x (a : Fin (k x)), μ.real {⟨x, a⟩} = menuSubsetMass k q S x / k x) ∧
        menuRisk μ q n ≤ ENNReal.ofReal (36 * menuSubsetCost n k q S ^ 2) := by
    obtain ⟨μ, hμ, _, he, hlog⟩ :=
      uniformMenuDesign (k := k) hn _ (isProbVec_menuSubsetMass k hq S)
    obtain ⟨T, hT, herror⟩ := hlog q hq
    refine ⟨μ, hμ, he, iInf₂_le_of_le T hT (iSup₂_le fun κ hκ => ?_)⟩
    have h := menuExposure_le_subsetCost k hn hq S
    exact (herror κ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg _) h _) (by norm_num)))
  obtain ⟨S, _, heq, least, optimal⟩ := menuSubsetMinimizer (k := k) hn q hq
  have hleast : IsLeast (Set.range (menuSubsetCost n k q)) (menuSubsetCost n k q S) := by
    refine ⟨⟨S, rfl⟩, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact least R
  have hD : menuDesignCost n k q = menuExposure n k q (menuSubsetMass k q S) :=
    hleast.csInf_eq.trans heq.symm
  obtain ⟨μ, hμ, _, hμrisk⟩ := upper S
  refine ⟨upper, ?_, ?_⟩
  · rw [hD, heq]
    exact iInf₂_le_of_le μ hμ hμrisk
  intro L hL hbudget ρ hρ hρ' hw
  rw [hD]
  refine le_iInf₂ fun ν hν => le_iInf₂ fun T hT => ?_
  obtain ⟨κ, hκ, _, hr⟩ := menuDesignLower hn q hq L hL hbudget hρ hρ' hw ν T
  refine le_iSup₂_of_le κ hκ ((ENNReal.ofReal_le_ofReal ?_).trans hr)
  have h := optimal _ (isProbVec_menuPopulation ν)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonneg _) h _) hρ.le) (by norm_num)

end BestPolicyValue.Causal.LogValue
