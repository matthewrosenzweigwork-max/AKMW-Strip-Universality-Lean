# Strip universality at cusps and double points of planar Coulomb gases

**Matthew Rosenzweig**

This repository contains the paper

> *Strip universality at cusps and double points of planar Coulomb gases*, Hexagon 2612.10541, version 1 ([PDF](paper/pdf/2612.10541v1.pdf), [TeX](paper/tex/AKMW_Hexagon.tex))

and a formalization of it in Lean 4, with [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## The result

Consider $N$ particles in the plane with the density proportional to $\prod_{j\lt k}|Z_j-Z_k|^2\prod_j e^{-NQ(Z_j)}$, that is, a two-dimensional Coulomb gas at inverse temperature two. For large $N$ the particles fill a compact set $D$, the droplet. The paper studies the gas near a cusp or a double point $p$ of the boundary of $D$, in the scale $s_N=(N\Delta Q(p))^{-1/2}$ of the distance between particles.

- **Theorem 1.1.** Rescale at the points of $D$ closest to $p$ among those at distance $T s_N$ from the boundary, with $T>0$ fixed. Near such points the droplet looks like the strip $|\mathrm{Re}\,z|\le T$. The point processes converge to a determinantal process with an explicit kernel: $K_T^{\mathrm f}$ for free confinement, and $K_T^{\mathrm h}$ if the particles are confined to $D$. This proves conjectures of Ameur, Kang, Makarov and Wennman.
- **Theorem 2.1.** More generally, let the rescaled droplets converge locally in area to a strip over a closed interval $I$. If the strengths $\lambda_N\in(0,\infty]$ of the confinement tend to $\lambda\in[0,\infty]$, the process converges to a determinantal process with a kernel $K_\lambda$ that depends only on $I$ and $\lambda$. (For a prescribed local droplet, $\lambda_N=\infty$.) On bounded sets the convergence is in total variation.
- **Corollaries 2.3 and 2.4.** They prescribe the width of the strip and give the decay of the one-point function outside it.

## The formalization

Every numbered result of the paper is stated and proved in Lean, with the definitions it needs. No proof is missing, and the only axioms are the three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

- **89 theorems with 107 definitions.** Their exact text was compared with the paper and approved by the author before the proofs were written, and has not changed since. They contain all numbered results, all confinement regimes, both kinds of singularity, the examples, and the formula comparisons with other papers.
- **Further claims.** Assertions that the paper makes in its text and inside its proofs are separate theorems of the library, also where the formal proof of a numbered result takes another route.

What each theorem says and where it is: [coverage](docs/COVERAGE.md). Which statement belongs to a given passage or formula of the paper: [passages](docs/PASSAGES.md). How the Lean text differs from the printed one, and what is not formalized: [errata and deviations](docs/ERRATA-AND-DEVIATIONS.md). What was checked, how, and what the checks do not show: [verification](docs/VERIFICATION.md).

| Directory | Content |
|---|---|
| [`lean/AKMWComparator`](lean/AKMWComparator) | Statements in files that need only Mathlib and Tau Ceti. **Start here** to read what is proved: [`Universality`](lean/AKMWComparator/Universality/Challenge.lean) (51 theorems: Theorem 1.1, the corollaries, examples and comparisons) and [`LocalUniversality`](lean/AKMWComparator/LocalUniversality/Challenge.lean) (38 theorems: Theorem 2.1 and the results of Sections 3 and 4, with 3 further claims). [`SingularGeometry`](lean/AKMWComparator/SingularGeometry/Challenge.lean) (37) and [`LimitKernels`](lean/AKMWComparator/LimitKernels/Challenge.lean) (39) contain further claims only. |
| [`lean/AKMW`](lean/AKMW) | The library. `Defs` has the 107 definitions, `Frozen` the 89 theorems, `Lib` the proofs and the further claims, `Provider` the link between a theorem and its proof. |
| [`docs`](docs) | The documents named above. |
| [`paper`](paper) | The published paper, the version that was formalized, and the [differences](paper/README.md) between them. |

The proofs in `lean/AKMW/Lib` are ordered by topic:

| Directory | Topic |
|---|---|
| `Geometry` | cusps, double points and their arcs; the closest points (Sections 1 and 2) |
| `Potential` | the equilibrium problem and the potentials (Section 3.1) |
| `Limit` | the rescaled potentials and weights (Section 3.1); compactness (Section 3.2) |
| `Growth` | the truncated logarithm and its energy (Section 3.2) |
| `Fourier` | the limiting kernels and spaces (Sections 2.2, 2.4 and 3.3); kernels of other papers |
| `Dbar` | the equation $\bar\partial u=h$ and weighted approximation (Section 4.1) |
| `Processes`, `Assembly` | correlation functions and point processes (Section 4.3); convergence of kernels (Section 4.2) and the main theorems |
| `Examples` | explicit droplets |

Numbers such as "(501-522)" in the comments are lines of [`paper/tex/AKMW_Final.tex`](paper/tex/AKMW_Final.tex), the text that was formalized. Labels such as `T2` or `N17` are those of the first column in the [coverage](docs/COVERAGE.md) table.

## Errata and deviations

See the [full list](docs/ERRATA-AND-DEVIATIONS.md).

- No numbered result of the paper had to be changed or weakened.
- One sentence (lines 893-894, on local droplets) is false in its widest reading. The author has clarified it: only the bounds and the continuity are meant. This is what Lean proves.
- A misprint in the definition of a cusp in an earlier paper, and misprints in a formula of another, are corrected as explained there.
- Nine points of the text are made precise in the statements, for example what "asymptotically tangent" means. In 16 places a proof takes another route than the paper. The assertions made on the printed route are then proved as separate theorems.
- The comparisons with other papers verify that explicit formulas agree. The theorems of those papers and their hypotheses are not formalized, and no proof uses them. Formulas of five papers from 1981 to 1984 are cited by the paper but not compared.

## Building and checking

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get
lake build AKMW
```

This downloads Mathlib in compiled form and compiles the needed part of Tau Ceti and the project. The following checks are also in the workflows of this repository.

```bash
python3 scripts/check-sources.py   # a quick check of the text: no sorry, and Solution.lean repeats Challenge.lean
lake build AKMWComparator
python3 scripts/check-axioms.py    # the axioms of every theorem
scripts/verify-comparator.sh       # lake comparator with all kernels of the toolchain (Linux, needs bubblewrap)
```

`lake comparator` checks that the theorems in `Solution.lean` have the statements in `Challenge.lean`, including all definitions behind them, and has the proofs checked by Lean's kernel and by the independent kernels that come with the toolchain. Whether a statement expresses the claim in the paper is a separate question, which only a reader can decide.

## Use of AI

The title page of the paper says that the author directed the work and that OpenAI's Astra-6.3 wrote the paper. The Lean code and the documentation in this repository were written by AI agents in Claude Code, also under the author's direction: Claude Opus 5.6, and Claude Sonnet 5.6 for the proofs of the explicit examples (`lean/AKMW/Lib/Examples`). The statements were compared with the paper by other instances of Claude Opus 5.6, which had not written them. The 89 main theorems and their definitions were approved by the author before the proofs were written. This is not a review by independent human experts. The proofs do not rest on trust in these models, since Lean's kernel checks them.

## License

**Proposed text, not in force.** This private draft grants no rights. The license below takes effect only when the author approves it and this notice is removed.

Copyright 2026 Matthew Rosenzweig. The Lean code, the scripts and the documentation are licensed under the [Apache License 2.0](LICENSE). The two TeX files and the PDF in [`paper`](paper) are not covered by it. Their license on Hexagon is [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). This license and an additional permission for the Palomar registry are described in [`paper/README.md`](paper/README.md). Neither permits the training of AI models.

The project contains no code from other projects. It depends on Tau Ceti and Mathlib and on the packages which they use (Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient), all under the Apache License 2.0, and on lean4-cli (MIT). They are downloaded by the build and not contained in this repository.
