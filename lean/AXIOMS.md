# Axioms and inputs

The main theorems take no unproved input. Their only hypotheses are the physical ones, strict binding and the density of a ground state. No published theorem is assumed, no hypothesis stands in for one, and the project declares no `axiom`.

Each main theorem depends only on the three standard axioms of Lean and Mathlib:

| Axiom | Content |
| --- | --- |
| `propext` | Two propositions that imply each other are equal |
| `Classical.choice` | The axiom of choice |
| `Quot.sound` | Related elements of a type have the same class in its quotient |

`Solution.lean` checks each main theorem against this list, and the build fails on any other axiom.
