# Changelog

## v2.1

- Add the separately stated positive-regular-density representation theorem (Theorem 2 of the integer preprint), with no interacting ground-state or binding hypothesis.
- The main strictly bound theorem calls the same theorem, removing duplicated assembly.
- Retain the nine v2.0 targets, including all five fractional targets. Challenge now contains ten targets with only Mathlib imports.
- Link the integer preprint at https://hexagonmath.org/2701.01021v1.
- Integrated native Challenge and Solution build (21,593 Lake jobs) and all ten named standard-axiom audits passed. Independent clean-source Paranoid Comparator subsequently matched all ten targets and all six kernels accepted (2 January 2027 UTC). See [VERIFICATION.md](VERIFICATION.md).

## v2.0

Extends the original molecular Kohn–Sham representability theorem to prescribed positive mean electron numbers, while retaining all four fixed-integer results.

- Attainment and stationary Kohn–Sham representation for every positive mean up to neutrality.
- The same results above neutrality when a strictly bound integer count exists at or above the mean.
- On the integer energy plateau, a criterion for attainment by a threshold ground state; no representation at threshold is asserted.
- For selected stretched equilateral H₃ ground-state mixtures, exclusion of the Lieb, global Kato, and absolute infinitesimally form-bounded potential classes.
- Five additional Lean theorem targets, for nine in total, all accepted by the independent clean-source Paranoid Comparator.

See [STATEMENT.md](STATEMENT.md) and [SCOPE.md](SCOPE.md#fractional-mean-statements).

## v1.0.1

Documentation-only release: add the Zenodo DOI badge to the README and integrate the relation to prior work into the opening of the written proof. The mathematical statements and Lean project are unchanged.

## v1.0

The first release. Four statements about molecules below their ionization threshold, with a written proof and a Lean proof of each:

- A ground state exists, the ground states span a space of finite dimension, and they decay exponentially at one rate.
- The density of every ground state, pure or mixed, is continuous and positive at every point. A potential in the class $`\mathcal C_2`$ represents it, in the sense of [STATEMENT.md](STATEMENT.md), and it is the only one up to a constant. This potential is smooth off the nuclei, and it differs from the attraction of the nuclei by a locally bounded function.

`lean/Challenge.lean` states the four theorems in one file that imports only Mathlib, and `lean/comparator.json` lets Lean's comparator check that the project proves exactly these statements.
