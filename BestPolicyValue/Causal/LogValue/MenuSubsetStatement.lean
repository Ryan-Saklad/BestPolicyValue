module

public import BestPolicyValue.Causal.LogValue.MenuAllocationStatement

@[expose] public section

/-! # A finite search for the best capped menu allocation -/

noncomputable section

namespace BestPolicyValue.Causal.LogValue

open BestPolicyValue.Foundations.Probability (IsProbVec)
open Finset

variable {d : ℕ}

/-- Select rows S for estimation and pay the full target weight outside S.
Inside S the cost is determined by the sum of the cube-root loads. -/
def menuSubsetCost (n : ℕ) (k : Fin d → ℕ) (q : Fin d → ℝ) (S : Finset (Fin d)) : ℝ :=
  (∑ x ∈ Sᶜ, q x) + Real.sqrt ((∑ x ∈ S, menuLoad (k x) (q x)) ^ 3 / n)

/-- Allocate proportionally to the loads on S. When this total is zero,
use the target distribution as a fixed fallback. -/
def menuSubsetMass (k : Fin d → ℕ) (q : Fin d → ℝ) (S : Finset (Fin d)) (x : Fin d) : ℝ :=
  let U := ∑ i ∈ S, menuLoad (k i) (q i)
  if U = 0 then q x else if x ∈ S then menuLoad (k x) (q x) / U else 0

/-- The best value of the capped sampling bound is the minimum of a finite
collection of costs, one for every subset of contexts. -/
def MenuSubsetOptimum : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ q : Fin d → ℝ, IsProbVec q →
    (⨅ m : {m : Fin d → ℝ // IsProbVec m}, menuExposure n k q m.1) =
      ⨅ S : Finset (Fin d), ((∑ x ∈ Sᶜ, q x) +
        Real.sqrt ((∑ x ∈ S, menuLoad (k x) (q x)) ^ 3 / n))

/-- A subset minimizing the finite cost gives an actual optimal allocation.
The optimization concerns the capped exposure bound for fixed designs. -/
def MenuSubsetMinimizer : Prop :=
  ∀ {d n : ℕ} {k : Fin d → ℕ} [∀ x, NeZero (k x)], 0 < n →
  ∀ q : Fin d → ℝ, IsProbVec q →
    ∃ S : Finset (Fin d), IsProbVec (menuSubsetMass k q S) ∧
      menuExposure n k q (menuSubsetMass k q S) = menuSubsetCost n k q S ∧
      (∀ R, menuSubsetCost n k q S ≤ menuSubsetCost n k q R) ∧
      ∀ m, IsProbVec m → menuExposure n k q (menuSubsetMass k q S) ≤ menuExposure n k q m

/-- For equally sized menus and decreasing target weights, scanning the
d+1 initial segments already gives the exact optimum. -/
def MenuPrefixOptimum : Prop :=
  ∀ {d n K : ℕ} [NeZero K], 0 < n →
  ∀ q : Fin d → ℝ, IsProbVec q → Antitone q →
    (⨅ m : {m : Fin d → ℝ // IsProbVec m}, menuExposure n (fun _ => K) q m.1) =
      ⨅ j : Fin (d + 1), menuSubsetCost n (fun _ => K) q
        (univ.filter (fun x : Fin d => x.val < j.val))

end BestPolicyValue.Causal.LogValue
