# The paper

M. Rosenzweig, *Strip universality at cusps and double points of planar Coulomb gases*, Hexagon 2612.10541, version 1, December 28, 2026.

| File | Content |
|---|---|
| `pdf/2612.10541v1.pdf` | the PDF served by Hexagon (21 pages). The numbers of theorems and equations used in this repository are those of this file. |
| `tex/AKMW_Hexagon.tex` | the TeX source of version 1 served by Hexagon |
| `tex/AKMW_Final.tex` | the text that was formalized. **All line numbers in this repository refer to it.** |
| `SHA256SUMS` | hashes of the three files |

The title page of the published version says that the author directed the work and that OpenAI's Astra-6.3 wrote the paper.

## Differences between the two TeX files

The formalization started from `AKMW_Final.tex`, a version of the same date. A line-by-line comparison finds 124 changed places. In 120 of them only the environment of a displayed formula changes: 50 formulas `\[ … \]` became `equation`, 7 `align*` became `align`, and `\notag` was added in some lines. The formulas are the same, but the published version numbers more of them. So the equation numbers differ: (1.12) in the published PDF is (1.8) if `AKMW_Final.tex` is compiled. This repository uses the published numbers. The other four are:

| `AKMW_Final.tex` | `AKMW_Hexagon.tex` | Change |
|---|---|---|
| line 1 | line 1 | class options `letterpaper,leqno` added |
| after line 52 | lines 53-56 | two `\thanks`, the address and the email address added |
| lines 408-409 | lines 412-414 | wording of the sentence on the use of AI |
| line 1690 | none | a `\clearpage` before the bibliography removed |

No formula and no other word of the text differs. To find a line of `AKMW_Final.tex` in the published file, add 0 for lines 1-52, 4 for lines 53-407, 5 for lines 410-1689, and 4 from line 1691 on.

## A clarification by the author

One sentence, the same in both files, was clarified by the author (lines 893-894, in the published file 898-899). Printed: "For a local droplet, the same assertions and continuity follow from (1.12)." Clarified: "For a local droplet, the same **bounds** and continuity follow from (1.12)." The files here keep the printed sentence. The reason is in [Errata and deviations](../docs/ERRATA-AND-DEVIATIONS.md#a-clarified-sentence).

## License

**Proposed text, not in force.** This private draft grants no rights. The license below takes effect only when the author approves it and this notice is removed.

Copyright 2026 Matthew Rosenzweig. The three files (two TeX files and the PDF) are not covered by the Apache License 2.0 of the rest of this repository. On Hexagon the article carries the license [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/), which grants hexagonmath.org a perpetual, non-exclusive right to distribute it and grants nobody permission to train or fine-tune AI models on it.

In addition, the author grants the [Palomar registry](https://submit.palomar-registry.org) a perpetual, non-exclusive permission to reproduce and publicly redistribute the three files, verbatim and for noncommercial purposes, as part of the permanent public copies of this repository and its history in PalomarArchive, and to process them with its automated reviewer for verification and registration. This permission does not include training or fine-tuning of AI models. All other rights are reserved.
