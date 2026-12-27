# Designing a Log to Estimate the Value of the Best Policy

Self-contained Lean 4 formalization of minimax fixed-design logging laws, finite subset and
scalar-balance context allocations, rank-based fixed-log risk bounds, and missing-action limiting
risk for estimating the optimal contextual policy value.

## Mathematical Overview

A trial has $d$ finite contexts indexed by $x$, with menu sizes $k_x \ge 1$ and known target
context probabilities $q_x \ge 0$ summing to $1$. Each context-action cell $(x, a)$ has an
arbitrary conditional outcome distribution on $[0, 1]$ with mean $\theta_{xa}$. A fixed design
chooses a joint logging probability law $\mu$ over cells before collecting $n \ge 1$ independent
records $((X_i, A_i), Y_i)$. Randomized estimators $T$ aim to minimize worst-case expected squared
error for the single scalar optimal policy value

$$V = \max_{\pi} \sum_x q_x \theta_{x, \pi(x)} = \sum_x q_x \max_a \theta_{xa}.$$

Let $A_x = k_x (1 + \log k_x)$ and $\ell_x = (q_x^2 A_x)^{1/3}$, and define the capped aggregate
exposure $W(m) = \sum_x q_x \min(1, \sqrt{A_x / (n m_x)})$ (taking $1$ when $m_x = 0$).

1. **Eq. (1) (`menu_value_eq_policy_sup`) and Theorem 1 (Choice of logging law,
   `optimal_menu_design`):** The optimal policy value equals the target-weighted sum of row
   maxima. The scalar balance equation $B = n t^3 = \sum_x \min(q_x, t \ell_x)$ has a unique
   positive root $t > 0$. Allocating context mass $m_x^* = \min(q_x, t \ell_x) / B$ and sampling
   actions uniformly within each context achieves minimax squared risk at most $36 B^2$ via a
   measurable deterministic estimator for every choice of menus. Whenever integer levels $L_x \ge 1$
   satisfy $\sum_x e^{-L_x/4} \le 1/32$ and $k_x^{1-\rho} \ge 2{,}560{,}000 \, L_x^3$ with
   $0 < \rho \le 1$, every i.i.d. logging design and randomized estimator incurs squared risk
   at least $\rho (23 B / 27)^2 / 400$.
2. **Eq. (6) (Row-level design bounds, `row_design_bounds`) and Eq. (9) (Subset-cost minimax
   sandwich, `menu_subset_risk`):** For any context distribution $m$, uniform within-row sampling
   attains squared risk at most $36 W(m)^2$ via a measurable deterministic estimator, while under
   the wide-menu condition any fixed joint design with context marginals $m$ incurs binary-outcome
   squared risk at least $\rho W(m)^2 / 400$. Optimizing over fixed designs gives
   $\rho D^2 / 400 \le \mathcal{R}_n^*(q) \le 36 D^2$, where $D$ is the optimal finite subset cost.
3. **Theorem 3 (Allocating a finite budget, `menu_subset_optimum`, `menu_allocation_bounds`,
   `menu_allocation_sharp`) and Example 4 (`menu_prefix_failure`):** The simplex minimum
   $D = \min_m W(m)$ equals the finite subset minimum
   $\min_S (\sum_{x \notin S} q_x + \sqrt{(\sum_{x \in S} \ell_x)^3 / n})$, attained by
   load-proportional sampling on an optimal subset $S$ (falling back to $q$ when the total load on
   $S$ vanishes). For equal menu sizes and decreasing target weights, the search reduces to $d + 1$
   prefixes, whereas for unequal menus a four-record two-context example with $k = (2, 1)$ and
   $q = (4/5, 1/5)$ shows that the unique optimal subset can fail to be a prefix even when both
   $q_x$ and $q_x / A_x$ strictly decrease. The scalar balance rule satisfies
   $(23/27) B \le D \le W(m^*) \le B$, and the factor $27/23$ is attained exactly on a nine-record
   two-context instance.
4. **Theorem 5 (Unequal logging probabilities, `menu_rank_risk`):** For any fixed logging law $\mu$
   sorted by increasing cell probability within each row and levels $\sum_x e^{-L_x/4} \le 1/32$,
   the fixed-log minimax squared risk lies between $(\sum_x q_x s_x)^2 / 100$ and
   $(\sum_x q_x \min(1/2, 6 r_x))^2$, where $r_x$ and $s_x$ are rank-based upper and lower row
   radii. On any subset $S$ of rows whose maximizing upper rank is unobserved or satisfies
   $j^{1-\rho} \ge 1{,}280{,}000 \, L_x^3$, the risk is at least
   $\rho (\sum_{x \in S} q_x r_x)^2 / 200$.
5. **Theorem 7 (The cost of missing a set, `missing_set_risk`):** For every set $E$ of cells,
   $\mathcal{R}_n(\mu, q) \ge q[E]^2 (1 - \mu(E))^n / 4$, where $q[E]$ is the target mass of rows
   meeting $E$. For fixed finite menus, $\mu$, and $q$, the minimax risk converges to
   $q[E_0]^2 / 4$ as $n \to \infty$ (where $E_0$ is the set of zero-probability cells), and equals
   $1/4$ exactly whenever $n = 0$ or $q[E_0] = 1$.

## Key Literature Context

- K. Gill, B. Kim, B. Bu, and E. Bu, *The cost of per-task audit caps for estimating pass@k*,
  Zenodo preprint, doi:10.5281/zenodo.25402800, December 2026 (Theorem 1 and Appendix A imply the
  uniform-design lower rate as $d,K\to\infty$ with $(\log d)^3=O(K^{1-\rho})$ for fixed $0<\rho<1$).
- J. Tan and V. Syrgkanis describe the [CausalSmith framework](https://arxiv.org/abs/2607.22511).
- CausalSmith, *Joint minimax risk for optimal value with growing treatment menus and
  sparse groups* (9 September 2026) and *Minimax estimation of the optimal personalized value with
  many discrete treatments* (29 September 2026), archived research records.
- Y. Hu, H. Zhu, E. Brunskill, and S. Wager, *Minimax-regret sample selection in randomized
  experiments*, ACM EC 2024, arXiv:2403.01386v2 (two-thirds power allocation).
- M. Shahverdikondori, J. Etesami, and N. Kiyavash, *Active context selection improves simple
  regret in contextual bandits*, arXiv:2605.20040, 2026.
- C. Xiao, Y. Wu, J. Mei, B. Dai, T. Lattimore, L. Li, C. Szepesvári, and D. Schuurmans,
  *On the optimality of batch policy optimization algorithms*, ICML 2021, PMLR 139:11362-11371
  (single-row sorted-count rank scale).
- L. Li, R. Munos, and C. Szepesvári, *Toward minimax off-policy value estimation*, AISTATS 2015,
  PMLR 38:608-616 (Theorem 1 missing-subset bound).
- T. T. Cai and M. G. Low, *Testing composite hypotheses, Hermite polynomials and optimal
  estimation of a nonsmooth functional*, Ann. Statist. 39:1012-1041, 2011.
- Y. Wu and P. Yang, *Chebyshev polynomials, moment matching, and optimal estimation of the
  unseen*, Ann. Statist. 47:857-883, 2019.
- D. Cohen and A. Kontorovich, *Local Glivenko-Cantelli*, COLT 2023, arXiv:2209.04054v4.
- S. Khan, M. Saveski, and J. Ugander, *Off-policy evaluation beyond overlap: Sharp partial
  identification under smoothness*, ICML 2024, PMLR 235 (following C. F. Manski, 1990).

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib with no external third-party Lean
dependencies:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all ten principal theorems.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
