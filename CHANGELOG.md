# Changelog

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
