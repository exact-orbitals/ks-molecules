# Changelog

## v1.0.1

Documentation-only release: add the Zenodo DOI badge to the README and integrate the relation to prior work into the opening of the written proof. The mathematical statements and Lean project are unchanged.

## v1.0

The first release. Four statements about molecules below their ionization threshold, with a written proof and a Lean proof of each:

- A ground state exists, the ground states span a space of finite dimension, and they decay exponentially at one rate.
- The density of every ground state, pure or mixed, is continuous and positive at every point. A potential in the class $`\mathcal C_2`$ represents it, in the sense of [STATEMENT.md](STATEMENT.md), and it is the only one up to a constant. This potential is smooth off the nuclei, and it differs from the attraction of the nuclei by a locally bounded function.

`lean/Challenge.lean` states the four theorems in one file that imports only Mathlib, and `lean/comparator.json` lets Lean's comparator check that the project proves exactly these statements.
