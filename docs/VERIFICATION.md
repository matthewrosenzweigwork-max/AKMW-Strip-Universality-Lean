# Verification

What was checked, on which files, and what these checks do not show.

## The 89 theorems and 107 definitions

The definitions and the statements of the 89 theorems in [`lean/AKMW/Frozen`](../lean/AKMW/Frozen) were written first. AI agents that had not written them compared them with the paper clause by clause. The author then approved the exact text. In the files, the approved text stands between the comments `FROZEN_ANCHOR_PREFIX_BEGIN` and `FROZEN_ANCHOR_PROOF_BEGIN`. The proofs were written afterwards, and the statements were not changed.

The complete library was verified on December 28, 2026, in a fresh clone, with Lean 4.37.0 on Linux:

| Check | Result |
|---|---|
| Build | all 535 modules, no `sorry` |
| Comparison with the approved text | all definitions and statements equal |
| Axioms | the 89 theorems and all 3,927 constants of the library use only `propext`, `Classical.choice` and `Quot.sound` |
| `lake comparator --paranoid` | the 89 theorems accepted: statements, axioms, and the proofs by six kernels (Lean in its default and its paranoid mode, lean4lean, nanoda, con-ron, con-leche) |
| Negative controls | altered statements and definitions, a `sorry`, a new axiom and a wrong proof were all rejected for the intended reason |
| `leanchecker` (replay by Lean's kernel) | 534 modules accepted; the root module contains only imports |

The library in this repository has the same code. Only comments were edited for publication, outside the approved text (references to working files were removed), and the root module `AKMW.lean` now also imports the 89 theorems. This was checked by comparing every file without its comments, and by the comparison of compiled constants below.

## The files in `AKMWComparator`

The four pairs of `Challenge.lean` and `Solution.lean` were made for this repository. They state the 89 theorems and 79 further ones in files that need only Mathlib and Tau Ceti. To make this possible, the definitions are repeated in the namespace `StripUniversality`. The following was checked on the files of this repository:

| Check | Result |
|---|---|
| Build in a fresh clone | all 543 modules of this repository; the only `sorry`s are the 168 in the Challenge files |
| Comparison of the compiled library with the one verified on December 28 | 535 modules, 4,016 constants, no difference |
| Comparison of the Challenge files with the library | all 168 statements and the definitions behind them agree after renaming (12 constants are equal by definition, not literally) |
| Axioms | the 168 theorems, in the library and in the Solution files, use only `propext`, `Classical.choice` and `Quot.sound` |
| `lake comparator --paranoid` | all four configurations accepted: statements, axioms, and the proofs by the six kernels named above |
| `leanchecker` | the four Solution modules accepted |

These checks were run on December 29, 2026, with Lean 4.37.0 on Linux. Afterwards only this page was completed; no Lean file was changed. The compiled files of Mathlib and Tau Ceti were reused.

## What these checks do not show

- **Fidelity.** No program can check that a Lean statement expresses the claim of the paper. This rests on the reviews by AI agents and on the approval by the author. There was no review by independent human experts.
- **The further claims.** The 79 further theorems, and the other results in `AKMW/Lib`, were built, checked for axioms, replayed, and compared with the paper by AI agents. The author did not approve their text one by one, nor the 26 further definitions which `SingularGeometry` and `LimitKernels` use.
- **The dependencies.** The proofs use Mathlib and Tau Ceti. The kernels check every declaration of these libraries that the theorems need. `leanchecker` was run on the modules of this project only. In the run of December 28, the compiled files of Mathlib and Tau Ceti were copies and were not rebuilt from source.
- **One run.** The run of December 28 was made once, on one machine. The negative controls are nine cases on two theorems. They show that the checks react to these faults, not that they find every kind of fault.
- **Independence of the kernels.** The six kernels read the same exported file. An error in the export could affect all of them.
- **Theorems of other papers.** See [what is not formalized](ERRATA-AND-DEVIATIONS.md#what-is-not-formalized). The proofs assume none of them: apart from the results in Mathlib and Tau Ceti, which are proved there, everything is proved in this repository.
