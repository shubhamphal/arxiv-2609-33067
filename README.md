# arxiv-2609-33067

Lean 4 formalization resolving the open almost-sure lower inequality in Section 4, Equation (22) (page 12) of Norbert Hegyvari, Thang Pham, and Boqing Xue, *Arithmetic Progressions in a Random Binary Subset-Sum Set* ([arXiv:2609.33067v1](https://arxiv.org/abs/2609.33067)): for the recursive generator sequence `X_0 = 1`, `X_{n + 1} = 2 X_n + u_n` and the maximal length `L_u(N)` of a nonconstant arithmetic progression in its subset-sum set inside `[1, N]`, an independent `Bernoulli(p)` binary sequence almost surely satisfies `exp(c sqrt(log N)) <= L_u(N)` for all sufficiently large `N` and every `0 < c < sqrt(2 log 2)` (in particular for `c = 1`), uniformly across every bias `p in [0, 1]`.

## Main results

- **All-bias almost-sure lower bound with constant `sqrt(2 log 2)`** (`allBias_maxAPLength_every_lt_sqrt_two_log_two`, `allBias_maxAPLength_liminf`, `fairBits_maxAPLength_unit_constant`, `fairBits_maxAPLength_lower`, `canonicalFairBits_maxAPLength_sharp`, `Arxiv260933067.lean#L6690`--`#L6937`): via an exposure-tilted paired-slot overlapping-window second moment, four-region Fourier and Toeplitz-Gaussian local central limit analysis, Paley-Zygmund concentration, and geometric-scale Borel-Cantelli, proves `sqrt(2 log 2) <= liminf_{N -> infty} log(L_u(N)) / sqrt(log N)` almost surely for every `p in [0, 1]`, including `c = 1` and the concrete fair-coin realization on `Nat -> Bool` (`fairCoinMeasure`, `canonicalFairBit`).
- **Matching all-bias disjoint-block-switch barrier** (`disjointBlockSwitch_barrier_allBias`, `#L6382`): for every `p in (0, 1)` and `0 < epsilon < 1 / 2`, almost surely no disjoint `r`-block digit-sum switch fits inside `floor((1/2 - epsilon) r^2)` digits for all sufficiently large `r`, showing that `sqrt(2 log 2)` is the exact threshold of the disjoint block-switch mechanism.
- **Inhomogeneous decaying-bias phase transition** (`summableBias_linear_lower`, `decayingBias_stretchedExp_lower`, `#L6010`--`#L6042`): for independent `Bernoulli(p_n)` bits, proves almost-sure linear growth `c_u N <= L_u(N)` when `sum_n p_n < infty`, and proves almost-sure stretched-exponential growth `exp(c (log N)^alpha) <= L_u(N)` for every `0 < c < (log 2)^{1 - alpha}` when `alpha in (0, 1)` and `p_n <= n^{-alpha}` eventually.
- **Deterministic hierarchy and Sturmian words** (`subsetSumSet_eq_pos_iff`, `maxAPLength_eq_self_iff`, `disjointBlockSwitch_maxAPLength`, `allOnes_maxAPLength_lower`, `eventuallyPeriodic_maxAPLength_lower`, `linearFactorComplexity_maxAPLength_lower`, `sturmianSeq_aperiodic_complexity_and_lower`, `polyFactorComplexity_maxAPLength_lower`, `universal_maxAPLength_lower`, `#L179`--`#L802`): establishes completeness rigidity at `u = 0`, the disjoint block-switch progression construction, `sqrt(N)` bounds for `u = 1` and eventually periodic sequences, pigeonhole factor-complexity bounds including irrational Sturmian sequences `s_theta` (`p_{s_theta}(m) = m + 1`, `0 < c < sqrt(log 2)`), and the uniform `exp(c sqrt(log N / log log N))` bound for all binary sequences.
- **Open scope**: the companion almost-sure upper inequality `L_u(N) <= exp(C sqrt(log N))` of Conjecture 1.3 (page 3) and Equation (22) (page 12) of Hegyvari, Pham, and Xue (and even any sub-power upper bound `L_u(N) = N^{o(1)}`), as well as whether `exp(c sqrt(log N)) <= L_u(N)` holds deterministically for all binary sequences or above `sqrt(2 log 2)` randomly, remain open (Section 1.1 of the companion paper).

## Repository layout

- `Arxiv260933067.lean` -- complete self-contained formalization (`0` `sorry`, `0` custom axioms, `5` Mathlib imports, `12` definitions and `17` exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- theorem-statement interface and configuration for independent kernel verification with `comparator`.
- `paper/arxiv_2609_33067.tex`, `paper/arxiv_2609_33067.pdf` -- companion AMS exposition with full proofs, numerical tables, and line-number index.
- `formalization.yaml` -- Palomar `v0.4` formalization metadata and declaration alignment.
- `docbuild/` -- documentation build configuration (`doc-gen4`).

## Build and verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

All exported theorems depend only on the standard Lean 4 axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License and registry

Licensed under Apache-2.0 (`LICENSE`). Metadata conforms to the Palomar registry specification (`https://submit.palomar-registry.org/`).
