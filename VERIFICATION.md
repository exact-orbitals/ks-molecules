# Verification of version 2.1

The v2.1 project retains the nine verified statements of v2.0 and adds one separately compared statement, `MolecularGround.positive_regular_density_representation`, corresponding to Theorem 2 in the [published integer paper](https://hexagonmath.org/2701.01021v1). The version 2.0 archive and paper citation remain unchanged.

An independent clean-source `lake comparator --paranoid` run on Linux x86_64 accepted the ten targets listed in [comparator.json](lean/comparator.json), matched their exact Challenge statements, and checked that each uses only `propext`, `Classical.choice`, `Quot.sound`. `Challenge.lean` imports only Mathlib. Its ten placeholder proofs are intentional comparator challenges; the Solution supplied all proof terms. Exit code 0: all six kernels accepted (Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default).

| Run | Result |
| --- | --- |
| Native integrated Challenge and Solution build, 1 January 2027 Mountain time | 21,593 Lake jobs; all ten named standard-axiom audits passed |
| Independent clean-source Comparator, 2 January 2027 UTC | 02:44:29–04:17:14 (1 h 32 min 45 s), uninterrupted, exit 0; all ten targets and all six kernels passed |

The official run used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and standard Bubblewrap sandbox isolation. No compiled project file was present before the run; only Mathlib and its dependencies came from the official cache. No sandbox protection or official verifier option was changed. The run was performed on a 15.7 GiB Linux host.

Exact verification input fingerprints:

- Verified Lean source tree (Git tree SHA): `f7c52594968955c30bbf72a663fb33675e96f574`.
- `comparator.json` SHA-256 `4295572dcd3ebfaed9bd89c988a32fa9abdcce3b0a7bb44e2ff0a40507541619`.
- `lake-manifest.json` SHA-256 `818959927ffb06c091d10d28f17c57e3e0f976f141f623162910ea7ccc3a7c93`.
- `lean-toolchain` SHA-256 `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`.
- Complete verifier transcript (unpacked) SHA-256 `de2d2d6fa7930b4e3023e0791007ff7a628ed0bd1a4540a50a00f3a087dd2a4c`.

All 1,687 manifest entries matched before and after that official verification. The subsequent release documentation refresh changes only `lean/README.md`, `lean/formalization.yaml` and the two corresponding checksum entries in `lean/MANIFEST.sha256`; no Lean source, build configuration, dependency, Challenge, Solution, comparator input or script changed. The updated manifest was checked against all entries. The official transcript and exact original source are retained as verification evidence.

The author reviewed the four archived integer Challenge statements and the two new definitions and standalone theorem, and confirmed their correspondence to the preprint. A separate independent statement review also passed the new definitions and theorem without changes. These checks are distinct from the kernel verification.

Formal verification checks the stated mathematical propositions. It does not alone establish that those propositions model the physical claims of the paper, and it is not journal peer review. See [SCOPE.md](SCOPE.md) for correspondence and [lean/README.md](lean/README.md) for reproduction instructions.
