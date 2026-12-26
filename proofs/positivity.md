# The density of a ground state is positive

This page puts the parts of the proof together that show that the density has no zero. The notation is that of the [overview](README.md#notation).

> **Theorem.** Let $`E_N<E_{N-1}`$, $`N\ge1`$. Every density of ground states has a representative that is [regular](density-regular.md) and positive at every point.

**The idea.** Suppose that the density is zero at a point. Then a ground state vanishes there. Let its electrons leave one after the other. The others keep the zero, until one electron is left in the field of the nuclei. For one electron the zero passes to all energy levels at once, and this is impossible.

## 1. From the density to a wave function

Let $`\rho=\sum_kw_k\rho_k`$ be the regular representative of the density, with ground states $`\Psi_k`$ and weights $`w_k\ge0`$ of sum one. Suppose $`\rho(p)=0`$ for some $`p`$. Some $`w_k`$ is positive, and this $`\Psi=\Psi_k`$ [vanishes at](density-regular.md#6-a-zero-of-the-density) $`p`$.

By the [small cases](small-cases.md) $`N\ge3`$, and the molecule is not a single nucleus at $`p`$. So some nucleus is not at $`p`$. By [statement 3](ground-states.md) $`\Psi`$ is a localized eigenvector. A translation moves $`p`$ to the origin.

## 2. Electrons leave until one or two stay

> **Lemma (descent).** Let a localized eigenvector of at least three electrons vanish at $`p`$. Then there is a localized eigenvector of at least three electrons that vanishes at $`p`$ and has escape data for which one or two electrons stay.

*Proof.* Induct on the number $`n`$ of electrons. Take [escape data](escape.md#statement) of the eigenvector, and let $`q<n`$ be the number of electrons that stay.

- The case $`q=0`$ does not occur, because at least two electrons [never leave all together](complete-escape.md).
- If $`q\ge3`$, the [ion at infinity](ion-at-infinity.md#statement) is a localized eigenvector of $`q`$ electrons that vanishes at $`p`$. Use the induction hypothesis for it.
- If $`q`$ is one or two, the eigenvector itself is as claimed. $`\square`$

## 3. One electron

The eigenvector of the lemma gives a [formal solution](formal-solutions.md) at some level $`b<0`$ of one electron: a series in the inverse distance of the electrons that leave, whose coefficients are functions of the last electron and are zero at the origin. The first coefficient is an eigenfunction of $`h=-\frac12\Delta-V`$ with the energy $`b`$.

The formal solution leads from the level $`b`$ to every other level of $`h`$: for an open set of directions there are complex vectors $`\zeta`$ and eigenfunctions such that all chains of derivatives along $`\zeta`$ and projections to levels give functions that are zero at the origin. The [theorem on all levels](all-levels.md#statement) has the exact property. If some nucleus is not at the origin, this property is [impossible](nuclei.md). So $`\rho`$ has no zero. $`\square`$

## The parts

| Part | Page |
| --- | --- |
| A regular density, and a zero of it | [density-regular.md](density-regular.md) |
| Up to two electrons, and one nucleus | [small-cases.md](small-cases.md) |
| Some electrons leave in a cone | [escape.md](escape.md), [two-estimates.md](two-estimates.md) |
| The others are left in a localized eigenvector | [ion-at-infinity.md](ion-at-infinity.md) |
| Electrons never leave all together | [shell-bound.md](shell-bound.md), [continuation.md](continuation.md), [complete-escape.md](complete-escape.md) |
| The expansion in the cone | [one-electron.md](one-electron.md), [staying-electrons.md](staying-electrons.md), [expansion.md](expansion.md), [zero-expansion.md](zero-expansion.md) |
| A formal solution if one electron stays | [formal-solutions.md](formal-solutions.md) |
| A formal solution if two electrons stay | [second-removal.md](second-removal.md) |
| From one level to all levels | [root-systems.md](root-systems.md), [one-jump.md](one-jump.md), [all-levels.md](all-levels.md) |
| From all levels to all of $`L^2`$ | [contours.md](contours.md), [continuum.md](continuum.md) |
| A zero on all levels is impossible if some nucleus is not at the origin | [nuclei.md](nuclei.md) |

## In Lean

| Here | Files in `lean/MolecularGround` |
| --- | --- |
| §1 | `Joins/Density` |
| §2 | `Joins/Descent` |
| §3 | `Joins/FormalSolutions` |

The statements that connect the parts are `Descent`, `ZeroGivesFormalSolution` and `NoFormalSolution` in `Statements/Density.lean`.
