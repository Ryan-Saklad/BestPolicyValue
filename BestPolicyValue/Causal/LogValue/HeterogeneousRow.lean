module

public import BestPolicyValue.Causal.LogValue.HeterogeneousScore

@[expose] public section

/-! # Controlling the largest empirical mean within one menu

Give each action a tilt proportional to its own logging probability.
At three times the row radius each shifted moment is at most the inverse
squared rank. Summing these weights costs a constant even for long menus.
No independence across actions or rows is used.

Cohen and Kontorovich, *Local Glivenko--Cantelli* (arXiv:2209.04054v4,
Lemmas 9 and 10, especially (27)), use logarithmic ranks and a summable
union bound for expectations of heterogeneous maxima. Xiao et al.,
*On the Optimality of Batch Policy Optimization Algorithms*
(arXiv:2104.02293, Theorem 1), give the related rank scale as a regret
lower bound for fixed sample counts. Here a clipped maximum of weighted
means from one random log is controlled in mean square.
-/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open MeasureTheory ProbabilityTheory Set
open BestPolicyValue.Foundations.Probability (exists_exp_clipped_max_le sq_le_shifted_exp)
open scoped ENNReal unitInterval

variable {d n : ℕ} {k : Fin d → ℕ}
    (μ : Measure (Σ x, Fin (k x))) (κ : Kernel (Σ x, Fin (k x)) I)

/-- The best expected outcome in a given context. -/
def menuRowValue (κ : Kernel (Σ x, Fin (k x)) I) (x : Fin d) : ℝ :=
  ⨆ a : Fin (k x), ∫ y, (y : ℝ) ∂κ ⟨x, a⟩

theorem measurable_menuRowEstimate (x : Fin d) :
    Measurable (menuRowEstimate (n := n) μ x) :=
  measurable_const.min (Measurable.iSup fun a => measurable_menuScore μ ⟨x, a⟩)

variable [∀ x, NeZero (k x)]

theorem menuRowEstimate_mem (x : Fin d) (D : Fin n → (Σ x, Fin (k x)) × I) :
    menuRowEstimate μ x D ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a : Fin (k x) => menuScore μ ⟨x, a⟩ D)
  rw [menuRowEstimate, ← ha]
  exact ⟨le_min zero_le_one (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    (menuReward_mem ⟨x, a⟩ (D i)).1)), min_le_left _ _⟩

theorem menuRowValue_mem [IsMarkovKernel κ] (x : Fin d) :
    menuRowValue κ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : Fin (k x) => ∫ y, (y : ℝ) ∂κ ⟨x, a⟩)
  rw [menuRowValue, ← ha]
  exact ruleMean_mem κ _

theorem rowUpper_pos (hn : 0 < n) (x : Fin d) : 0 < rowUpper μ n x := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a : Fin (k x) =>
    cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)))
  rw [rowUpper, ← ha, cellNoise]
  split
  · have hl : 0 ≤ Real.log ((a.val : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (by positivity))
    exact lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  · exact zero_lt_one

omit [∀ x, NeZero (k x)] in
/-- A small row radius forces every action to be logged often enough
for its rank-specific union weight. -/
theorem rowUpper_count (hn : 0 < n) (x : Fin d) (a : Fin (k x))
    (h : 3 * rowUpper μ n x < 1) :
    0 < μ.real {⟨x, a⟩} ∧
      9 * (1 + Real.log ((a.val : ℝ) + 1)) ≤
        n * μ.real {⟨x, a⟩} * (3 * rowUpper μ n x) ^ 2 := by
  have hlt : rowUpper μ n x < 1 := by linarith only [h]
  have hb : cellNoise n (μ.real {⟨x, a⟩}) (1 + Real.log ((a.val : ℝ) + 1)) ≤ rowUpper μ n x :=
    le_ciSup (Set.finite_range (fun i : Fin (k x) =>
      cellNoise n (μ.real {⟨x, i⟩}) (1 + Real.log ((i.val : ℝ) + 1)))).bddAbove a
  have hp : 0 < μ.real {⟨x, a⟩} := by
    by_contra he
    rw [cellNoise, ite_eq_right he] at hb
    exact (not_le_of_gt hlt) hb
  rw [cellNoise, ite_eq_left hp] at hb
  have hs : Real.sqrt ((1 + Real.log ((a.val : ℝ) + 1)) / (n * μ.real {⟨x, a⟩})) ≤
      rowUpper μ n x := by
    by_contra! ht
    exact (not_lt_of_ge hb) (lt_min hlt ht)
  have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < n * μ.real {⟨x, a⟩})).mp
    (Real.sqrt_le_iff.mp hs).2
  exact ⟨hp, by linarith only [hh]⟩

variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]

omit [∀ x, NeZero (k x)] in
/-- Either sign of the shifted moment fits its rank-specific allowance. -/
theorem integral_menuEnvelope_rank (hn : 0 < n) (x : Fin d) (a : Fin (k x))
    (h : 3 * rowUpper μ n x < 1) {t : ℝ}
    (ht : |t| = n * μ.real {⟨x, a⟩} * (3 * rowUpper μ n x) / 2) :
    ∫ D, menuEnvelope μ κ ⟨x, a⟩ (3 * rowUpper μ n x) t D ∂logLaw μ id κ n ≤
      1 / ((a.val : ℝ) + 1) ^ 2 := by
  obtain ⟨hp, hc⟩ := rowUpper_count μ hn x a h
  have hl : 0 ≤ Real.log ((a.val : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  refine (integral_menuEnvelope_le μ κ hn _ hp h.le ht).trans ?_
  calc
    _ ≤ Real.exp (-(Real.log ((a.val : ℝ) + 1) + Real.log ((a.val : ℝ) + 1))) :=
      Real.exp_le_exp.mpr (by linarith only [hc, hl])
    _ = _ := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity : 0 < (a.val : ℝ) + 1),
        sq, one_div]

/-- Sum of the shifted upper and lower envelopes at the row threshold. -/
def menuPair (n : ℕ) (x : Fin d) (a : Fin (k x))
    (D : Fin n → (Σ x, Fin (k x)) × I) : ℝ :=
  let b := 3 * rowUpper μ n x
  let t := n * μ.real {⟨x, a⟩} * b / 2
  menuEnvelope μ κ ⟨x, a⟩ b t D + menuEnvelope μ κ ⟨x, a⟩ b (-t) D

omit [∀ x, NeZero (k x)] in
theorem integrable_menuPair (hn : 0 < n) (x : Fin d) (a : Fin (k x)) :
    Integrable (menuPair μ κ n x a) (logLaw μ id κ n) :=
  (integrable_menuEnvelope μ κ hn _ _ _).add (integrable_menuEnvelope μ κ hn _ _ _)

theorem integral_sum_menuPair_le (hn : 0 < n) (x : Fin d) (h : 3 * rowUpper μ n x < 1) :
    ∫ D, ∑ a : Fin (k x), menuPair μ κ n x a D ∂logLaw μ id κ n ≤ 4 := by
  let f := fun i : ℕ => 4 / ((i : ℝ) + 1)
  have hb := rowUpper_pos μ hn x
  have pair (a : Fin (k x)) :
      ∫ D, menuPair μ κ n x a D ∂logLaw μ id κ n ≤ f a.val - f (a.val + 1) := by
    let t := n * μ.real {⟨x, a⟩} * (3 * rowUpper μ n x) / 2
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    dsimp only [menuPair]
    rw [integral_add (integrable_menuEnvelope μ κ hn _ _ t)
      (integrable_menuEnvelope μ κ hn _ _ (-t))]
    refine le_trans (add_le_add
      (integral_menuEnvelope_rank μ κ hn x a h (t := t) (abs_of_nonneg ht))
      (integral_menuEnvelope_rank μ κ hn x a h (t := -t)
        (by rw [abs_neg, abs_of_nonneg ht]))) ?_
    dsimp only [f]
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) a.val]
  rw [integral_finsetSum _ fun a _ => integrable_menuPair μ κ hn x a]
  refine le_trans (Finset.sum_le_sum fun a _ => pair a) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i + 1)), Finset.sum_range_sub']
  have h0 : f 0 = 4 := by norm_num [f]
  rw [h0]
  exact sub_le_self _ (by dsimp only [f]; positivity)


omit [IsProbabilityMeasure μ] in
theorem menuRow_sq_le_sum (hn : 0 < n) (x : Fin d) (h : 3 * rowUpper μ n x < 1)
    (D : Fin n → (Σ x, Fin (k x)) × I) :
    (menuRowEstimate μ x D - menuRowValue κ x) ^ 2 ≤
      2 * (3 * rowUpper μ n x) ^ 2 +
        (3 * rowUpper μ n x) ^ 2 / 2 * ∑ a : Fin (k x), menuPair μ κ n x a D := by
  let b := 3 * rowUpper μ n x
  let S := fun a : Fin (k x) => menuScore μ ⟨x, a⟩ D
  let V := fun a : Fin (k x) => ∫ y, (y : ℝ) ∂κ ⟨x, a⟩
  let H := |menuRowEstimate μ x D - menuRowValue κ x|
  obtain ⟨a, bound⟩ := exists_exp_clipped_max_le S V (menuRowValue_mem κ x).2
  let t := n * μ.real {⟨x, a⟩} * b / 2
  obtain ⟨hp, hc⟩ := rowUpper_count μ hn x a h
  have hb : 0 < b := mul_pos (by norm_num) (rowUpper_pos μ hn x)
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht4 : 4 ≤ t * b := by
    have hl : 0 ≤ Real.log ((a.val : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (by positivity))
    dsimp only [t, b]
    linarith only [hc, hl]
  have hfactor : 8 / t ^ 2 ≤ b ^ 2 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos ht)]
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht4 2
    rw [mul_pow] at hs
    linarith only [hs]
  have hsingle : Real.exp (-t * b) * Real.exp (t * H) ≤ menuPair μ κ n x a D := by
    change _ ≤ Real.exp (-|t| * b) * Real.exp (t * (S a - V a)) +
        Real.exp (-|-t| * b) * Real.exp (-t * (S a - V a))
    rw [abs_neg, abs_of_pos ht, ← mul_add]
    exact mul_le_mul_of_nonneg_left (bound t ht.le) (Real.exp_pos _).le
  have hsum : menuPair μ κ n x a D ≤ ∑ i, menuPair μ κ n x i D :=
    Finset.single_le_sum (f := fun i => menuPair μ κ n x i D)
      (fun i _ => by dsimp [menuPair, menuEnvelope]; positivity) (Finset.mem_univ a)
  rw [← sq_abs]
  exact (sq_le_shifted_exp ht (show 0 ≤ H from abs_nonneg _) b).trans
    (add_le_add le_rfl (mul_le_mul hfactor (hsingle.trans hsum) (by positivity) (by positivity)))

omit [IsProbabilityMeasure μ] in
theorem menuRow_sq_mem (x : Fin d) (D : Fin n → (Σ x, Fin (k x)) × I) :
    (menuRowEstimate μ x D - menuRowValue κ x) ^ 2 ∈ Icc (0 : ℝ) 1 := by
  have hT := menuRowEstimate_mem μ x D
  have hV := menuRowValue_mem κ x
  have h : |menuRowEstimate μ x D - menuRowValue κ x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hV.2, hT.1], by linarith only [hV.1, hT.2]⟩
  rw [← sq_abs]
  exact ⟨sq_nonneg _, pow_le_one₀ (abs_nonneg _) h⟩

theorem integrable_menuRow_sq (x : Fin d) :
    Integrable (fun D => (menuRowEstimate μ x D - menuRowValue κ x) ^ 2)
      (logLaw μ id κ n) :=
  integrable_of_mem_Icc (((measurable_menuRowEstimate μ x).sub_const _).pow_const 2)
    (menuRow_sq_mem μ κ x)

/-- Mean squared error for a single context with arbitrarily many actions,
including the case of a missing cell. -/
theorem integral_menuRow_sq_le (hn : 0 < n) (x : Fin d) :
    ∫ D, (menuRowEstimate μ x D - menuRowValue κ x) ^ 2 ∂logLaw μ id κ n ≤
      36 * (rowUpper μ n x) ^ 2 := by
  let P := logLaw μ id κ n
  let b := 3 * rowUpper μ n x
  have hi := integrable_menuRow_sq (n := n) μ κ x
  by_cases h : 3 * rowUpper μ n x < 1
  swap
  · have h1 : ∫ D, (menuRowEstimate μ x D - menuRowValue κ x) ^ 2 ∂P ≤ 1 := by
      simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun D => (menuRow_sq_mem μ κ x D).2)
    exact h1.trans (by nlinarith only [h])
  let F := fun D => ∑ a : Fin (k x), menuPair μ κ n x a D
  have hF : Integrable F P := integrable_finsetSum _ fun a _ => integrable_menuPair μ κ hn x a
  calc
    _ ≤ ∫ D, 2 * b ^ 2 + b ^ 2 / 2 * F D ∂P :=
      integral_mono hi ((integrable_const _).add (hF.const_mul _)) (menuRow_sq_le_sum μ κ hn x h)
    _ = 2 * b ^ 2 + b ^ 2 / 2 * ∫ D, F D ∂P := by
      rw [integral_add (integrable_const _) (hF.const_mul _), integral_const_mul (b ^ 2 / 2)]
      simp
    _ ≤ 2 * b ^ 2 + b ^ 2 / 2 * 4 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (integral_sum_menuPair_le μ κ hn x h) (by positivity))
    _ = _ := by dsimp only [b]; ring

end BestPolicyValue.Causal.LogValue
