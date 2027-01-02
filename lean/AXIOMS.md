# Axioms and inputs

The four strictly-bound molecular, one positive-regular-density and five fractional-mean theorems use the hypotheses stated in
[`Challenge.lean`](Challenge.lean). Each theorem may depend only on these three standard axioms
of Lean and Mathlib.

| Axiom | Content |
| --- | --- |
| `propext` | Two propositions that imply each other are equal |
| `Classical.choice` | The axiom of choice |
| `Quot.sound` | Related elements of a type have the same class in its quotient |

[`Solution.lean`](Solution.lean) checks the transitive axiom dependencies of all ten
[configured targets](comparator.json) and rejects any dependency outside this list.
[`scripts/check_axioms.lean`](scripts/check_axioms.lean) imports the audited Solution and reports
those dependencies. The official Comparator uses the same list to check the proof-bearing
solution against the single Mathlib-only Challenge. See the
[release verification instructions](README.md#independent-verification) for the clean source run and
independent replay.
