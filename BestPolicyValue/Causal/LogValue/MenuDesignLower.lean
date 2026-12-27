module

public import BestPolicyValue.Causal.LogValue.MenuDesignLowerStatement
public import BestPolicyValue.Causal.LogValue.HeterogeneousHybrid
public import BestPolicyValue.Causal.LogValue.PrefixMixtures
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

@[expose] public section

/-! # Wide menus force a lower bound for every fixed logging design

Within each context the least sampled half of the menu is enough. The
risk bound therefore depends only on the logging population and the menu
sizes. The action labels need not be ordered in the experiment.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open MeasureTheory ProbabilityTheory Finset

variable {d n j k L : ℕ} {K : Fin d → ℕ} {ρ p : ℝ}

/-- The logging population is a probability vector including any absent contexts. -/
theorem isProbVec_menuPopulation (μ : Measure (Σ x, Fin (K x))) [IsProbabilityMeasure μ] :
    IsProbVec (menuPopulation μ) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => measureReal_nonneg, ?_⟩
  calc
    _ = ∑ c, μ.real {c} := (Fintype.sum_sigma (fun c => μ.real {c})).symm
    _ = 1 := by rw [sum_measureReal_singleton]; simp

private theorem half_menu (m : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i) (hk : 0 < k) :
    ∃ j, 0 < j ∧ j ≤ k ∧ k ≤ 2 * j ∧
      ∀ i : Fin k, i.val < j → m (Tuple.sort m i) ≤ 2 * ((∑ a, m a) / k) := by
  let a : Fin k := ⟨k / 2, Nat.div_lt_self hk (by decide)⟩
  let e := Tuple.sort m
  have hu : k ≤ 2 * (k - a.val) := by change k ≤ 2 * (k - k / 2); omega
  have h : ((k - a.val : ℕ) : ℝ) * m (e a) ≤ ∑ i, m i := by
    calc
      _ = ∑ _i ∈ Ici a, m (e a) := by rw [sum_const, nsmul_eq_mul, Fin.card_Ici]
      _ ≤ ∑ i ∈ Ici a, m (e i) := sum_le_sum fun i hi => Tuple.monotone_sort m (mem_Ici.mp hi)
      _ ≤ ∑ i, m (e i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hm _
      _ = _ := Equiv.sum_comp e m
  have hu' : (k : ℝ) ≤ 2 * ((k - a.val : ℕ) : ℝ) := by exact_mod_cast hu
  have h1 : m (e a) ≤ 2 * ((∑ i, m i) / k) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hu' (hm (e a))]
  refine ⟨a.val + 1, Nat.succ_pos _, a.isLt, by change k ≤ 2 * (k / 2 + 1); omega, ?_⟩
  exact fun i hi => (Tuple.monotone_sort m (show i ≤ a from Nat.lt_succ_iff.mp hi)).trans h1

private theorem half_menu_log (hk : 0 < k) (hj : k ≤ 2 * j) (hL : 1 ≤ L)
    (hρ : 0 < ρ) (hw : 2560000 * (L : ℝ) ^ 3 ≤ (k : ℝ) ^ (1 - ρ)) :
    800 * L ^ 2 ≤ j ∧ ρ / 2 * (1 + Real.log k) ≤
      Real.log (1 + j / (1280000 * (L : ℝ) ^ 3)) := by
  have hj' : (k : ℝ) ≤ 2 * j := by exact_mod_cast hj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < k := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hw' : 2560000 * (L : ℝ) ^ 3 ≤ k := by
    refine hw.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hk1 (show 1 - ρ ≤ 1 by linarith)
  constructor
  · have h2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by decide)
    have : 800 * (L : ℝ) ^ 2 ≤ j := by nlinarith
    exact_mod_cast this
  · have hlog : 1 ≤ Real.log k := by
      apply (Real.le_log_iff_exp_le hk').mpr
      linarith [Real.exp_one_lt_d9, one_le_pow₀ hL1 (n := 3)]
    refine le_trans (show ρ / 2 * (1 + Real.log k) ≤ ρ * Real.log k by nlinarith) ?_
    rw [← Real.log_rpow hk']
    apply Real.log_le_log (by positivity)
    calc
      _ = (k : ℝ) / (k : ℝ) ^ (1 - ρ) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hk', show ρ + (1 - ρ) = 1 by ring,
          Real.rpow_one]
      _ ≤ (2 * j : ℝ) / (2560000 * (L : ℝ) ^ 3) :=
        div_le_div₀ (by positivity) hj' (by positivity) hw
      _ = j / (1280000 * (L : ℝ) ^ 3) := by field_simp; ring
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

private def halfSignal (n k : ℕ) (p ρ : ℝ) : ℝ :=
  Real.sqrt ρ * cellNoise n p (1 + Real.log k) / 4

private theorem halfSignal_bounds (n k : ℕ) (p : ℝ) (hρ : ρ ≤ 1) :
    0 ≤ halfSignal n k p ρ ∧ halfSignal n k p ρ ≤ 1/2 := by
  have h : 0 ≤ cellNoise n p (1 + Real.log k) ∧ cellNoise n p (1 + Real.log k) ≤ 1 := by
    unfold cellNoise
    split
    · exact ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩
    · exact ⟨zero_le_one, le_rfl⟩
  unfold halfSignal
  have hu := (mul_le_of_le_one_left h.1 (Real.sqrt_le_one.mpr hρ)).trans h.2
  exact ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.1) (by norm_num), by linarith⟩

private theorem halfSignal_cost (hn : 0 < n) (hk : 0 < k) (hp : 0 ≤ p) (hρ : 0 < ρ) :
    n * (4 * halfSignal n k p ρ ^ 2 * (2 * p)) ≤ ρ / 2 * (1 + Real.log k) := by
  have hz : 0 ≤ 1 + Real.log k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact add_nonneg zero_le_one (Real.log_nonneg hk1)
  rcases hp.eq_or_lt with h | hp'
  · rw [← h, mul_zero, mul_zero, mul_zero]
    exact mul_nonneg (by positivity) hz
  have hnp : 0 < (n : ℝ) * p := by positivity
  have h : cellNoise n p (1 + Real.log k) ^ 2 ≤ (1 + Real.log k) / (n * p) := by
    rw [cellNoise, ite_eq_left hp']
    refine (pow_le_pow_left₀ (le_min zero_le_one (Real.sqrt_nonneg _)) (min_le_right 1 _) 2).trans ?_
    exact (Real.sq_sqrt (div_nonneg hz hnp.le)).le
  rw [le_div_iff₀ hnp] at h
  unfold halfSignal
  rw [div_pow, mul_pow (Real.sqrt ρ), Real.sq_sqrt hρ.le]
  linarith [mul_le_mul_of_nonneg_left h hρ.le]

private theorem half_menu_priors [NeZero k] (m : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hn : 0 < n) (hL : 1 ≤ L) (hρ : 0 < ρ)
    (hw : 2560000 * (L : ℝ) ^ 3 ≤ (k : ℝ) ^ (1 - ρ)) :
    ∃ p r : (Fin k → Bool) → ℝ, IsProbVec p ∧ IsProbVec r ∧
      (7 : ℝ) / 16 ≤ ∑ s, (p s - r s) * (if ∃ a, s a = true then 1 else 0) ∧
      (∑ s, ∑ t, (p s - r s) * (p t - r t) *
        (1 + ∑ a, (4 * halfSignal n k ((∑ i, m i) / k) ρ ^ 2 * m a) *
          (if s a = true ∧ t a = true then (1 : ℝ) else 0)) ^ n) ≤
            (1 / Real.exp (L / 4)) ^ 2 := by
  have hk := NeZero.pos k
  obtain ⟨j, hj, hjk, hj', hmass⟩ := half_menu m hm hk
  have : NeZero j := ⟨hj.ne'⟩
  obtain ⟨hlarge, hlog⟩ := half_menu_log hk hj' hL hρ hw
  have h0 : 0 ≤ (∑ i, m i) / k := div_nonneg (sum_nonneg fun i _ => hm i) (by positivity)
  refine permuted_prefix_priors hL hlarge hjk _ (Tuple.sort m)
    (by positivity) ?_ ((halfSignal_cost hn hk h0 hρ).trans hlog)
  intro i
  exact ⟨mul_nonneg (by positivity) (hm _),
    mul_le_mul_of_nonneg_left (hmass (i.castLE hjk) i.isLt) (by positivity)⟩

/-- No action design within a context can beat its uniform design by more than
a constant factor in the wide-menu regime. -/
theorem menuDesignLower : MenuDesignLower := by
  intro d n k _ hn q hq L hL hb ρ hρ hρ' hw μ _ T _
  let M (x : Fin d) := halfSignal n (k x) (menuPopulation μ x / k x) ρ
  choose p r hp hr hgap hgram using fun x => half_menu_priors
    (fun a : Fin (k x) => μ.real {⟨x, a⟩}) (fun _ => measureReal_nonneg) hn (hL x) hρ (hw x)
  obtain ⟨κ, hκ, hbin, h⟩ := hetero_hybrid_risk μ q hq M (fun x => 1 / Real.exp (L x / 4))
    (fun x => halfSignal_bounds _ _ _ hρ') (fun _ => by positivity) hb p r hp hr hgap hgram T
  refine ⟨κ, hκ, hbin, (ENNReal.ofReal_le_ofReal ?_).trans h⟩
  have he : (∑ x, q x * M x) = Real.sqrt ρ * menuExposure n k q (menuPopulation μ) / 4 := by
    unfold menuExposure
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun x _ => by unfold M halfSignal; ring
  rw [he, div_pow, mul_pow (Real.sqrt ρ), Real.sq_sqrt hρ.le]
  exact le_of_eq (by ring)

end BestPolicyValue.Causal.LogValue
