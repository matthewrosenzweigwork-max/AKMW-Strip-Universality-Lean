# Coverage

This page lists the theorems of the formalization with their place in the paper and an account of what they say. The [table of passages](PASSAGES.md) goes the other way: from each passage and formula of the paper to the theorems.

- **Lines** refer to [`paper/tex/AKMW_Final.tex`](../paper/tex/AKMW_Final.tex), the text that was formalized. For the published TeX, see the [differences](../paper/README.md). Numbers of theorems and equations are those of the published PDF.
- **Labels** are used in the comments of the Lean files: `T` for theorems, `L`, `P`, `C` for the lemmas, the proposition and the corollaries, `N` for assertions in the text, `S` for steps of proofs, and `O` for statements that the paper does not make but that support the definitions or the hypotheses.
- The accounts are summaries. The exact statements are in the linked files, and with all definitions in the files `Challenge.lean`.
- Differences from the printed text are listed under [errata and deviations](ERRATA-AND-DEVIATIONS.md).

Notation: `dA = dx dy / π`; `Δ = ∂∂̄` is a quarter of the usual Laplacian `Δ₀`; `Q` is the potential, `σ` the equilibrium measure, `D` the droplet; `λ` is the strength of the confinement (`λ = 1` free, `λ = ∞` hard); `I` is a closed interval, `I°` its interior. Vertical bars in formulas are written `∣`.

## Theorem 1.1, its corollaries, examples and comparisons

51 theorems, in [`AKMWComparator/Universality`](../lean/AKMWComparator/Universality/Challenge.lean).

| Label | Place in the paper | Lines | Theorem | Content |
|---|---|---|---|---|
| T1 | Theorem 1.1, (1.13) | 218-241, 243-255 | [`singular_free`](../lean/AKMW/Frozen/SingularFree.lean) | Free confinement under the hypothesis (1.15) on the two boundary arcs, at a cusp (one branch) or a double point (two branches). For every depth `T > 0`, the processes rescaled at the points of the branch closest to the tip at distance `T s_N` from the boundary converge to the process with kernel `K_T^f`; all `k`-point functions converge locally uniformly. |
| T1 | Theorem 1.1, (1.14) | 218-241, 243-255 | [`singular_hard`](../lean/AKMW/Frozen/SingularHard.lean) | Hard confinement under the hypothesis (1.15) on the two boundary arcs, at a cusp or a double point, also for local droplets. The limit has kernel `K_T^h`; the `k`-point functions converge locally uniformly off the lines `∣Re z∣ = T`. |
| T1 | Theorem 1.1 | 218-241 | [`akmw_universality`](../lean/AKMW/Frozen/AkmwUniversality.lean) | Universality at the singularities of Ameur, Kang, Makarov and Wennman. At every conformal cusp and every double point `p` with `ΔQ(p) > 0` the boundary arcs have a common tangent. For every local branch, every `T > 0`, every choice of closest points at depth `T s_N` and every choice of asymptotically tangent axes, the free limit (in the unrestricted problem) and the hard limit hold. At a double point of a local droplet, `p ∈ supp σ` is assumed. |
| N22 | after Lemma 2.2 | 653-663 | [`cusp_hasOneBranch`](../lean/AKMW/Frozen/CuspHasOneBranch.lean) | Every conformal cusp satisfies the hypothesis on the arcs: near the tip the droplet is the tip together with one branch between two graphs that are tangent to one direction. |
| N22 | after Lemma 2.2 | 665-676 | [`doublePoint_hasTwoBranches`](../lean/AKMW/Frozen/DoublePointHasTwoBranches.lean) | At a double point near which the droplet has positive area, the droplet is the tip together with two branches on opposite sides, each between two tangent graphs. |
|  | after Lemma 2.2 | 674-676 | [`area_pos_of_mem_support`](../lean/AKMW/Frozen/AreaPosOfMemSupport.lean) | If `p ∈ supp σ` and `ΔQ(p) > 0`, the droplet has positive area in every disc around `p`. |
| L1 | Lemma 2.2 | 587-597, 612-639 | [`depth`](../lean/AKMW/Frozen/Depth.lean) | Closest points at a given depth. For small `δ` there is a point of the branch closest to the tip at distance `δ` from the boundary. At each such point, `δ` is small compared with the height, the horizontal distances to the two arcs are `δ (1 + o(1))`, and the distance to each of the arcs is exactly `δ`. |
| C1 | Corollary 2.3 | 749-757 | [`width`](../lean/AKMW/Frozen/Width.lean) | Prescribed width. If the gap of the two arcs is `~ A y^m` with `m > 1`, and the centers have height `~ α s_N^{1/m}` and offset `u s_N + o(s_N)` from the midline, then the limiting process has kernel `K_λ` of the strip over the interval of length `A α^m` centered at `-u`. |
| C2 | Corollary 2.4, (2.25) | 794-802 | [`tail_right_pos`](../lean/AKMW/Frozen/TailRightPos.lean) | Decay of the one-point function to the right of a strip that is bounded on that side, for `0 < λ < ∞`: at distance `r` it is asymptotic to an explicit constant times `e^{-2λr²}/r`. |
| C2 | Corollary 2.4 | 805 | [`tail_left_pos`](../lean/AKMW/Frozen/TailLeftPos.lean) | The same decay to the left of a strip that is bounded on that side, for `0 < λ < ∞`. |
| C2 | Corollary 2.4 | 802, 805 | [`tail_zero`](../lean/AKMW/Frozen/TailZero.lean) | Decay for `λ = 0`: at distance `r` from the strip the one-point function is asymptotic to `1/(4r²)`, on each side on which the strip is bounded. |
| C2 | Corollary 2.4 | 806-807 | [`total_mass`](../lean/AKMW/Frozen/TotalMass.lean) | If `I` is bounded, the integral of the one-point function `K_λ(x, x)` over all `x ∈ ℝ` is the length of `I`, for every `0 ≤ λ ≤ ∞`. |
| N02 | Introduction | 101 | [`regular_count`](../lean/AKMW/Frozen/RegularCount.lean) | In the unrestricted problem, at a boundary point near which `D` is the closure of a `C¹` domain, `N σ(B(p, s_N)) → 1/2`, where `σ` is the equilibrium measure. |
| N03 | Introduction | 105-108 | [`singular_count`](../lean/AKMW/Frozen/SingularCount.lean) | At a cusp or a double point the number `N σ(B(p, R s_N))` tends to `0` for every `R > 0`. |
| N04 | Introduction; (2.21) | 126-128, 686-691 | [`droplet_tendsto_strip`](../lean/AKMW/Frozen/DropletTendstoStrip.lean) | At centers of depth `T s_N` the rescaled droplet converges to the strip `∣Re z∣ ≤ T`: the indicator functions converge locally uniformly off the walls, and the sets converge locally in area. |
| N05 | Introduction; after Corollary 2.3 | 130-141, 771-780 | [`center_distance`](../lean/AKMW/Frozen/CenterDistance.lean) | If the gap of the arcs is `~ A y^m`, the centers are at distance `~ (2 T s_N / A)^{1/m}` from the tip. This is much larger than `s_N` and of order `N^{-1/(2m)}`: `N^{-1/4}` for `m = 2` and `N^{-1/3}` for `m = 3/2`. |
| N08 | after Theorem 1.1 | 257-258 | [`mem_support_of_branch`](../lean/AKMW/Frozen/MemSupportOfBranch.lean) | The hypothesis on the arcs implies `p ∈ supp σ`. |
| N09 | after Theorem 1.1 | 259-265 | [`segment_example`](../lean/AKMW/Frozen/SegmentExample.lean) | The union of the disc `∣Z - 2∣ ≤ 1` and the segment `[-1, 1]` is a local droplet for `Q = ∣Z - 2∣²`. The origin, an inner point of the segment, is a double point but does not belong to `supp σ`, and the droplet has no interior points near it. The Gibbs measures for hard confinement are the same as for the disc alone. So `p ∈ supp σ` cannot be dropped at a double point of a local droplet. |
| N10 | Section 1.2 | 267-271 | [`kernel_translate`](../lean/AKMW/Frozen/KernelTranslate.lean) | Under the translation by `ih` the kernels `K_T^f` and `K_T^h` change by a phase only, so all correlation functions are invariant. |
| N10 | Abstract; Section 1.2 | 61-62, 270-271 | [`process_translate`](../lean/AKMW/Frozen/ProcessTranslate.lean) | The limiting point processes are invariant under translations in the tangential direction. |
| N35 | Section 1.1 | 157-186 | [`onePoint`](../lean/AKMW/Frozen/OnePoint.lean) | The one-point functions are `F_T(2 Re z)` in the free case and `1_{∣Re z∣ ≤ T} F_T^h(2 Re z)` in the hard case, as in the two conjectures. |
| N36 | Section 1.1, (1.6), (1.7) | 145-154 | [`FT_entire`](../lean/AKMW/Frozen/FTEntire.lean) | `γ`, `F_T` and `F_T^h` are entire, and `F_T` is real and positive on the real line. |
| N11 | Section 1.2, (1.16) | 271-282 | [`kernel_mass`](../lean/AKMW/Frozen/KernelMass.lean) | The integral of `K_T^f(x, x)` over `ℝ` and the integral of `K_T^h(x, x)` over `[-T, T]` are both `2T`. On `[-T, T]` the hard one-point function is strictly larger than the free one. |
| N12 | Section 1.4 | 369-371 | [`one_sided_example`](../lean/AKMW/Frozen/OneSidedExample.lean) | The functions `e^{j(z - T)}` are bounded by one on the strip and unbounded to its right, so control on the strip alone does not give compactness. |
| N13 | Section 2.1 | 435-441 | [`mem_support_of_area`](../lean/AKMW/Frozen/MemSupportOfArea.lean) | For a local droplet, local convergence in area to a strip implies `p ∈ supp σ`. |
| N19 | after Theorem 2.1 | 532 | [`Kker_univ`](../lean/AKMW/Frozen/KkerUniv.lean) | For `I = ℝ` the limiting kernel is the Ginibre kernel, for every `λ`. |
| N19 | after Theorem 2.1 | 532-535 | [`regular_area`](../lean/AKMW/Frozen/RegularArea.lean) | At a `C¹` boundary point the rescaled droplet converges in area to a half-plane. |
| N19 | after Theorem 2.1 | 532-541 | [`regular_universality`](../lean/AKMW/Frozen/RegularUniversality.lean) | Universality at a `C¹` boundary point with `ΔQ(p) > 0`: the limit is the half-plane process with kernel `K_λ`, for every confinement regime. |
| N19 | after Theorem 2.1 | 532-541 | [`Kker_halfPlane`](../lean/AKMW/Frozen/KkerHalfPlane.lean) | The free half-plane kernel is `G(z, w) ∫_{-∞}^0 γ(z + w̄ - t) dt`. |
| N20 | (2.13) | 543-551 | [`J_one`](../lean/AKMW/Frozen/JOne.lean) | `J_1(t) = √(π/2) e^{t²/2}`; the ratio `J_∞/J_1` is the integral of `γ(t - u)` over `2I` and is bounded below by a positive constant on `2I°`. |
| N20 | after Theorem 2.1 | 552-559 | [`Kker_strip`](../lean/AKMW/Frozen/KkerStrip.lean) | For `I = [-T, T]` the kernels `K_1` and `K_∞` are `K_T^f` and `K_T^h`, so Theorem 2.1 contains the kernels of Theorem 1.1. |
| N38 | after Theorem 2.1 | 561-565 | [`J_change`](../lean/AKMW/Frozen/JChange.lean) | The change of variables `u = 2x` in `J_λ`, for `λ < ∞`, which gives the function `Φ` of Byun and Seo. |
| N21 | (2.15) | 569-578 | [`edge_values`](../lean/AKMW/Frozen/EdgeValues.lean) | At the edge of the half-plane the one-point function is `1/2` in the free case and has the limit `log 2` from inside in the hard case. |
| N22 | Section 2.3 | 657-662, 700-707 | [`singularity_arcs_regular`](../lean/AKMW/Frozen/SingularityArcsRegular.lean) | The arcs at a conformal cusp or a double point are real analytic for `y > 0`, with `f''(y) = O(1/y)`. |
| N24 | Section 2.3 | 698-718 | [`bisectrix_comparison`](../lean/AKMW/Frozen/BisectrixComparison.lean) | Comparison with the coordinates of Ameur, Kang, Makarov and Wennman. The arcs are assumed to be real analytic for `y > 0` with `f''(y) = O(1/y)`, as `singularity_arcs_regular` proves at cusps and double points. Seen from the centers, the tip lies in the direction `-iτ`. Near the centers the nearest points on the two arcs are unique and depend smoothly on the center, and the tangent of the set of equal distance to both arcs tends to the vertical. |
| N25 | Section 2.3 | 720-742 | [`singular_rescaled`](../lean/AKMW/Frozen/SingularRescaled.lean) | The limits of Theorem 1.1 also hold with the scale `(N ΔQ(a_N))^{-1/2}` built from the value of `ΔQ` at the center. |
| T1, T2, O7 | not a statement of the paper |  | [`doublePoint_witness`](../lean/AKMW/Frozen/DoublePointWitness.lean) | An explicit potential whose droplet in the unrestricted problem has a double point at `0`, with `ΔQ(0) > 0` and two branches. So the hypotheses of Theorem 1.1 for a free double point can be satisfied. |
| N42, O7 | after Theorem 1.1 | 254-255, 777 | [`cusp_witness`](../lean/AKMW/Frozen/CuspWitness.lean) | The filled deltoid is a local droplet with a (3,2)-cusp at `3/2`, and the gap of its arcs is `~ (2/3)^{3/2} y^{3/2}`. |
|  | Section 1.3 | 316-321 | [`ameur_kernels`](../lean/AKMW/Frozen/AmeurKernels.lean) | The rotation by `π/2` turns the two strip kernels of Ameur into `K_T^f` and `K_T^h`. |
|  | Section 3.3 | 1252-1254 | [`ameur_spaces`](../lean/AKMW/Frozen/AmeurSpaces.lean) | For `I = [-T, T]` the images of the transform for `λ = 1` and `λ = ∞` are, after rotation by `π/2`, the two spaces of entire functions that Ameur defines by a growth bound, with the same norms. |
|  | Section 1.3 | 286-296 | [`kly_kernel`](../lean/AKMW/Frozen/KlyKernel.lean) | The critical limiting kernel of Krüger, Lee and Yang, centered midway between the two arcs and multiplied by `π t_c`, is `K_T^f`, and every `T > 0` occurs. |
|  | Section 1.3; after Theorem 2.1 | 329-330, 561-567 | [`byunSeo`](../lean/AKMW/Frozen/ByunSeo.lean) | The kernels of Byun and Seo for symmetric walls with `ρ = 4T` are `K_λ` for `0 < λ < ∞` and, for two hard walls, `K_T^h`. |
|  | after Theorem 2.1 | 535-541 | [`edge_kernels`](../lean/AKMW/Frozen/EdgeKernels.lean) | The half-plane kernels are those of Hedenmalm and Wennman (free), of Cronvall and Wennman (hard) and of Ameur, Kang and Seo (`0 < λ < ∞`). |
|  | after Corollary 2.3 | 787-789 | [`aks_zero`](../lean/AKMW/Frozen/AksZero.lean) | The limiting one-point function of Ameur, Kang and Seo for vanishing confinement is the diagonal of the half-plane kernel `K_0`. |
|  | after Corollary 2.3 | 787-789 | [`aks_zero_limit`](../lean/AKMW/Frozen/AksZeroLimit.lean) | The one-point functions of the half-plane kernels `K_λ` converge pointwise to that of `K_0` as `λ` decreases to `0`. |
|  | after Corollary 2.3 | 784-786 | [`forresterHonner_zero`](../lean/AKMW/Frozen/ForresterHonnerZero.lean) | The density of Forrester and Honner for a permeable boundary, with the misprints of their formula (5.38) corrected, is the diagonal of the half-plane kernel `K_0`. |
|  | Section 1.3 | 296-297 | [`fks_kernel`](../lean/AKMW/Frozen/FksKernel.lean) | The kernel of Fyodorov, Khoruzhenko and Sommers for weakly non-Hermitian matrices is `K_T^f` with `T = π α ν / 2`, up to a phase, a constant factor and a change of variables. |
|  | Section 1.3 | 298-299 | [`acv_kernel`](../lean/AKMW/Frozen/AcvKernel.lean) | The weak non-Hermiticity kernel of Akemann, Cikovic and Venker is `K_T^f` with `T = π α / 2`, up to a phase, a rotation by `π/2` and the change of scale. |
|  | Section 1.3 | 300-302 | [`byunNoda_kernel`](../lean/AKMW/Frozen/ByunNodaKernel.lean) | The bulk kernel of Byun and Noda is `K_T^f` after rotation by `π/2`. |
|  | Section 1.3 | 296-300, 327-329 | [`ameurByun_freeOnePoint`](../lean/AKMW/Frozen/AmeurByunFreeOnePoint.lean) | The free one-point function of Ameur and Byun is that of `K_T^f` after rotation by `π/2`. |
|  | Section 1.3 | 306-308 | [`ameurByun_onePoint`](../lean/AKMW/Frozen/AmeurByunOnePoint.lean) | The hard one-point function of Ameur and Byun is that of `K_T^h` after rotation by `π/2`, off the boundary of the strip. |

## Theorem 2.1 and Sections 3 and 4

38 theorems, in [`AKMWComparator/LocalUniversality`](../lean/AKMWComparator/LocalUniversality/Challenge.lean).

| Label | Place in the paper | Lines | Theorem | Content |
|---|---|---|---|---|
| T2 | Theorem 2.1 | 501-522 | [`local_area_universality`](../lean/AKMW/Frozen/LocalAreaUniversality.lean) | Local area universality. Let the rescaled droplets converge locally in area to the strip `S_I` over a closed interval `I` with interior, and let `λ_N > 0` tend to `λ ∈ [0, ∞]`. Then the rescaled point processes converge, in law and in total variation on bounded Borel sets, to the determinantal process with kernel `K_λ`. All `k`-point functions converge in `L¹_loc`, and locally uniformly if `λ < ∞`. For a local droplet only hard confinement `λ_N = ∞` is considered. |
| T2, N17 | after Theorem 2.1 | 524 | [`local_area_universality_along`](../lean/AKMW/Frozen/LocalAreaUniversalityAlong.lean) | Theorem 2.1 along a subsequence of particle numbers on which the droplets converge in area and `λ_N` converges. |
| N18 | after Theorem 2.1; end of Section 4 | 524-530, 1636-1641 | [`hard_locally_uniform`](../lean/AKMW/Frozen/HardLocallyUniform.lean) | Hard confinement: if the indicator functions of the rescaled droplets converge locally uniformly off the walls of the strip, then all `k`-point functions converge locally uniformly off the walls. |
| L2 | Lemma 3.1 | 904-910 | [`density_near_boundary`](../lean/AKMW/Frozen/DensityNearBoundary.lean) | In the unrestricted problem there is a neighborhood of `∂D` in which `σ = 1_D ΔQ dA`, `Q̂ = Q` on `D`, and `Δ₀ Q̂ = 4 · 1_D ΔQ` as distributions. |
| L2 | Lemma 3.1 | 911-913 | [`density_near_point`](../lean/AKMW/Frozen/DensityNearPoint.lean) | Near a boundary point `p` with `ΔQ(p) > 0`, in both settings, `σ = 1_D ΔQ dA`, `Δ₀ Q̂ = 4 · 1_D ΔQ` as distributions, `Q̂ = Q` almost everywhere on `D`, and `Q̂` is `C^{1,α}` for every `α < 1`. |
| L3 | Lemma 3.2 | 972-981 | [`limit_potential`](../lean/AKMW/Frozen/LimitPotential.lean) | Under local convergence in area, the rescaled potentials `Ψ_N` converge locally uniformly to `∣z∣² - 2 d_I(Re z)²`. The rescaled weights `M_N` are eventually bounded on compact sets and converge to `m_λ` in `L¹_loc`, and locally uniformly if `λ < ∞`. |
| P1 | Proposition 3.3 | 1089-1104 | [`polynomial_growth`](../lean/AKMW/Frozen/PolynomialGrowth.lean) | Compactness. If `P` has degree `< N` and `∫_D ∣P∣² e^{-NQ} dA ≤ 1`, then on each compact set, for large `N`, the rescaled polynomial `f_N` is at most `C (2 + ∣z∣)^A e^{Ψ_N/2}`, with constants independent of `N`, of `P` and of the compact set. If moreover `∫ ∣P_N∣² w_N dA ≤ 1` over the whole plane and `λ_N → λ`, then every subsequence of `f_N` has a locally uniformly convergent subsequence, and each limit is entire, has the same growth bound relative to `Ψ`, and has norm at most one in `L²(m_λ dA)`. |
| L4 | Lemma 3.4 | 1258 | [`transform_isometry`](../lean/AKMW/Frozen/TransformIsometry.lean) | The transform `𝓑` maps functions of finite norm `‖b‖_λ` to entire functions and is an isometry into `L²(m_λ dA)`. |
| L4 | Lemma 3.4 | 1259-1260 | [`exists_transform_eq`](../lean/AKMW/Frozen/ExistsTransformEq.lean) | Every entire function with the growth bound of Proposition 3.3 and norm at most one in `L²(m_λ dA)` is the transform of a function `b` with `‖b‖_λ ≤ 1`. |
| L4 | Lemma 3.4, (3.33) | 1261-1265 | [`Lker_reproducing`](../lean/AKMW/Frozen/LkerReproducing.lean) | `L_λ` is the reproducing kernel of the image of the transform. |
| L5 | Lemma 4.1 | 1386-1394 | [`hormander`](../lean/AKMW/Frozen/Hormander.lean) | Hörmander's estimate. Let `Φ` be subharmonic with `Δ₀ Φ ≥ c > 0` near the support of a smooth compactly supported `h`. Then `∂̄u = h` has a solution with `∫ ∣u∣² e^{-Φ} ≤ (4/c) ∫ ∣h∣² e^{-Φ}`. |
| L6 | Lemma 4.2 | 1434-1448 | [`weighted_approximation`](../lean/AKMW/Frozen/WeightedApproximation.lean) | Weighted polynomial approximation. The cut-off transform `χ_R 𝓑 b` of a test function `b` is approximated by rescaled polynomials of degree `< N`. The squared error, with weight `e^{-Ψ_N}` and with weight `M_N`, is at most a constant times the integral of `∣𝓑 b∣² e^{-Ψ_N}` over `R ≤ ∣z∣ ≤ 2R`. The constant does not depend on `R`, `N` or `b`; the bound holds for large `R` and `N ≥ N₀(R)`. |
| N01 | Introduction | 91-92 | [`density_interior`](../lean/AKMW/Frozen/DensityInterior.lean) | In the interior of the droplet, wherever `Q` is `C²`, `ΔQ ≥ 0` and the equilibrium measure is `ΔQ dA`. |
| N06 | Section 1.2 | 195-200 | [`existsUnique_equilibrium`](../lean/AKMW/Frozen/ExistsUniqueEquilibrium.lean) | The weighted energy has exactly one minimizer among the compactly supported probability measures. |
| N14 | Section 2.1; (3.1), (3.3) | 451-452, 863-886 | [`variational`](../lean/AKMW/Frozen/Variational.lean) | Euler-Lagrange conditions: `Q̂ ≤ Q` almost everywhere on `ℂ` in the unrestricted problem and almost everywhere on `D` for a local droplet, and `Q̂ = Q` almost everywhere for `σ`. Hence the weights `w_N` (for a local droplet, those with `λ_N = ∞`) are at most `e^{-N Q̂}` almost everywhere on `ℂ`. |
| N15 | Section 2.1 | 471-478 | [`partition_zero`](../lean/AKMW/Frozen/PartitionZero.lean) | For `λ_N = 0` the partition function is infinite. |
| N15 | Section 2.1 | 474-478 | [`weight_zero_asymp`](../lean/AKMW/Frozen/WeightZeroAsymp.lean) | For `λ_N = 0`, as a function of one particle the Gibbs density is, up to a factor independent of this particle, of exact order `∣Z∣^{-2}` at infinity, so its integral over a disc of radius `R` grows like a positive constant times `log R`. |
| N37 | Section 2.1 | 466-467 | [`weight_one`](../lean/AKMW/Frozen/WeightOne.lean) | The case `λ_N = 1` is free confinement. |
| N16 | Section 2.2, (2.11) | 491-499 | [`eJ_bounds`](../lean/AKMW/Frozen/EJBounds.lean) | `0 < J_∞ ≤ J_λ ≤ J_0 < ∞` on `2I°`, and `J_λ` is finite at the endpoints if `λ > 0`. |
| N26, O6 | Section 3.1 | 888-894 | [`hatQ_bounds`](../lean/AKMW/Frozen/HatQBounds.lean) | `Q̂` is a constant plus `2 ∫ log ∣z - w∣ dσ(w)`, with convergent integrals; it is bounded below and locally bounded. In the unrestricted problem `Q ≤ Q̂` on the droplet, with equality almost everywhere there; for a local droplet `Q̂` is continuous. |
| N27, O3 | Section 3.1 | 896-902 | [`partition_finite`](../lean/AKMW/Frozen/PartitionFinite.lean) | For `λ_N > 0` (for a local droplet, `λ_N = ∞`), all nonzero polynomials of degree `< N` have positive finite norm, the partition function is positive and finite, and the Gibbs measure is a probability measure. |
| N39 | Section 3.1, (3.7), (3.8) | 958-970 | [`VN_tendsto`](../lean/AKMW/Frozen/VNTendsto.lean) | The rescaled potentials `V_N` converge locally uniformly to `∣z∣²`. |
| N40 | Section 3.2, (3.19) | 1081-1087 | [`pull_isometry`](../lean/AKMW/Frozen/PullIsometry.lean) | The passage to rescaled polynomials preserves the norm, and carries `∣P∣ e^{-N Q̂/2}` to `∣f_N∣ e^{-Ψ_N/2}` up to the factor `s_N`. |
| N41 | Section 3.3 | 1247-1251 | [`evaluation_bounded`](../lean/AKMW/Frozen/EvaluationBounded.lean) | `J_λ(t) ≥ c e^{t²/2}` on `2I°`, and point evaluation of the transform is bounded, uniformly on compact sets. |
| N28 | Section 3.3, (3.41), (3.42) | 1337-1351 | [`core_dense`](../lean/AKMW/Frozen/CoreDense.lean) | Smooth functions with compact support in `2I°` are dense for `‖·‖_λ`, and their transforms are square integrable with respect to `e^{-Ψ}`. |
| N30 | Section 4.2, (4.18) | 1548-1604 | [`kernel_convergence`](../lean/AKMW/Frozen/KernelConvergence.lean) | Orthonormal polynomial bases exist, and the holomorphic factors `L^{(N)}(z, w)` of the rescaled correlation kernels converge to `L_λ(z, w)` locally uniformly in both variables. |
| N31, O4 | Section 4.3, (4.22) | 1613-1633 | [`kPoint_eq_det`](../lean/AKMW/Frozen/KPointEqDet.lean) | The `k`-point functions of the rescaled process are determinants of the rescaled correlation kernel at every point, and the process is determinantal. |
| O4 | Section 4.3 | 1607-1612 | [`kPoint_density`](../lean/AKMW/Frozen/KPointDensity.lean) | The explicit marginal integral `kPoint` is the density of the `k`-th factorial moment measure of the rescaled process. |
| N32 | Section 4.3 | 1642-1644 | [`Kker_projection`](../lean/AKMW/Frozen/KkerProjection.lean) | `K_λ` is the kernel of the orthogonal projection of `L²(dA)` onto `√m_λ` times the image of the transform. |
| T2, N34, O5 | Section 4.3 | 1676-1688 | [`process_unique`](../lean/AKMW/Frozen/ProcessUnique.lean) | A determinantal law with the limiting kernel is unique. Its existence is part of Theorem 2.1. |
| O1 | not a statement of the paper |  | [`borelSpace_pointMeasure`](../lean/AKMW/Frozen/BorelSpacePointMeasure.lean) | The evaluation sigma-algebra on locally finite point configurations is the Borel sigma-algebra of the vague topology. This shows that convergence in law, as defined here, has its usual meaning. |
| O2 | not a statement of the paper |  | [`energy_parts_finite`](../lean/AKMW/Frozen/EnergyPartsFinite.lean) | For a compactly supported probability measure, both parts of the weighted energy that could produce `∞ - ∞` are finite. So the energy is well defined. |
| O2 | not a statement of the paper |  | [`energy_parts_finite_local`](../lean/AKMW/Frozen/EnergyPartsFiniteLocal.lean) | The same for the constrained problem that defines a local droplet. |
| S1 | proof of Lemma 3.2 | 985-987, 1028-1034 | [`uniform_W2q`](../lean/AKMW/Frozen/UniformW2q.lean) | Uniform interior `W^{2,q}` bound for the rescaled potentials `Ψ_N`, `1 < q < ∞`. The Calderón-Zygmund constant depends only on the radius and `q`. |
| S2 | proof of Proposition 3.3 | 1112-1176 | [`dirichlet_local`](../lean/AKMW/Frozen/DirichletLocal.lean) | Local droplets, for large `N` and polynomials `P` of degree `< N` with `∫_D ∣P∣² e^{-NQ} dA ≤ 1`: the truncated logarithms `v_N` of (3.22) are locally Lipschitz with compact support, satisfy `Δ₀ v_N ≥ -ρ_N` with `0 ≤ ρ_N ≤ C 1_{D_N}`, and have uniformly bounded Dirichlet energy. |
| S2 | proof of Proposition 3.3 | 1112-1181 | [`dirichlet_free`](../lean/AKMW/Frozen/DirichletFree.lean) | The same in the unrestricted problem, after `v_N` is set to zero deep inside the droplet. This is possible since `v_N` vanishes in a collar inside the droplet when the constant `C₀` is large. |
| S3 | proof of Lemma 3.4, (3.37) | 1287-1299 | [`partial_fourier`](../lean/AKMW/Frozen/PartialFourier.lean) | For an entire `f` with the growth of Proposition 3.3 and `g = e^{z²/2} f`, the partial Fourier transform of `g` in the vertical variable is `ĝ(x, t) = e^{tx} ĝ(0, t)` as a distribution, and it depends continuously on `x`. |
| T2, S4 | end of Section 4 | 1684-1688 | [`laplace_functional_tendsto`](../lean/AKMW/Frozen/LaplaceFunctionalTendsto.lean) | In the setting of Theorem 2.1 the Laplace functionals of the rescaled processes converge, on nonnegative continuous functions with compact support, to that of the determinantal process with kernel `K_λ`. |

## Further claims

These 79 theorems are assertions that the paper makes in the text or inside a proof. They are proved in the library and repeated in the files of `AKMWComparator`.

### [`AKMWComparator/LocalUniversality`](../lean/AKMWComparator/LocalUniversality/Challenge.lean): 3

| Lines | Theorem | Content |
|---|---|---|
| 1035-1042 | [`Limit.subsequence_along`](../lean/AKMW/Lib/Limit/Compactness.lean) | Compactness of the rescaled potentials, along particle numbers `n j → ∞`. Every subsequence has a further subsequence along which `Ψ_N` converges locally uniformly. If `Ψ'` is a subsequential limit, then `0 = 1_{D_N} (Ψ_N - V_N) → 1_{S_I} (Ψ' - ∣·∣²)` in `L¹_loc`, where the first equality holds a.e. on each compact set for large `N`, so `1_{S_I} (Ψ' - ∣·∣²) = 0`. |
| 1060-1070 | [`Limit.infinite_confinement_along`](../lean/AKMW/Lib/Limit/Confinement.lean) | The rescaled weights for `λ_N → ∞` in Lemma 3.2, along particle numbers `n j → ∞`. On the strip: the bound and the limit displayed in lines 1061-1064. On a compact set `K` off the strip: a gap `c_K > 0`, the two bounds of `∫_K M_N` for finite and for infinite `λ_N`, and their convergence to zero; hence `∫_K M_N → 0`. |
| 1223-1228 | [`Limit.tendsto_local_mass_along`](../lean/AKMW/Lib/Limit/LocalMass.lean) | If the rescaled polynomials `f_N` converge to `f` locally uniformly along a subsequence of particle numbers, then along this subsequence `∫_{B_R} ∣f∣² m_λ = lim ∫_{B_R} ∣f_N∣² M_N ≤ 1`. |

### [`AKMWComparator/SingularGeometry`](../lean/AKMWComparator/SingularGeometry/Challenge.lean): 37

| Lines | Theorem | Content |
|---|---|---|
| 218-240, 698-742 | [`Assembly.akmw_universality_conventions`](../lean/AKMW/Lib/Assembly/Conventions.lean) | Theorem 1.1 in the conventions of Ameur, Kang, Makarov and Wennman, for cusps and double points with `ΔQ(p) > 0`. Every local branch is bounded by two arcs (see `cusp_hasOneBranch` and `doublePoint_hasTwoBranches`); at a double point each of the two branches has its own arcs and its own direction `τ` from the tip into the branch. Hard confinement: if the tip is on the positive imaginary axis, then `e^{iθ_N} → -τ`. Free confinement: if the imaginary axis is tangent to the bisectrix `{d₋ = d₊}`, then `e^{2iθ_N} → τ²`; the convention does not fix the orientation of the axis, so `e^{iθ_N}` is close to `τ` or to `-τ`, possibly depending on `N`, and the limit is the same. In both cases such angles exist, and the limits hold with the scale `(N ΔQ(p))^{-1/2}` and with the scale `(N ΔQ(a_N))^{-1/2}`. The height `y₁` up to which the arcs are used is any small one. At a double point of a local droplet, `p ∈ supp σ` is assumed. |
| 730-742 | [`Processes.convergesLocallyInTV_dilate`](../lean/AKMW/Lib/Processes/DilateLimit.lean) | Let `P` be the law of a locally finite configuration whose factorial moment measures have locally integrable densities `r k`, `k ≥ 1`, and let `κ_j → 1`. Then the laws of the configurations multiplied by `κ_j` converge to `P` in total variation on every bounded Borel set. No bound on the densities and no continuity is assumed. |
| 720-742 | [`Processes.localLimit_div`](../lean/AKMW/Lib/Processes/DilateLocalLimit.lean) | If the rescaled processes with the scales `s j` have a local limit with kernel `K`, then so do the processes with the scales `s j / κ j`, for every `κ j → 1`. The convergence of the `k`-point functions is locally uniform on `U^k` if `U` is open and the limit is continuous there. |
| 720-742 | [`Processes.singular_free_rescaled`](../lean/AKMW/Lib/Processes/DilateStrip.lean) | Theorem 1.1 for free confinement, at the scale `(N ΔQ(a_N))^{-1/2}` built from the value of `ΔQ` at the center. It is deduced from the limit at the scale `(N ΔQ(p))^{-1/2}` by dilation with `κ_N = (ΔQ(a_N) / ΔQ(p))^{1/2} → 1`, as in the paper. |
| 720-742 | [`Processes.singular_hard_rescaled`](../lean/AKMW/Lib/Processes/DilateStrip.lean) | Theorem 1.1 for hard confinement, at the scale `(N ΔQ(a_N))^{-1/2}` built from the value of `ΔQ` at the center, deduced by dilation as in the free case. |
| 254-255, 776-778 | [`Geometry.conformal_cusp_distance`](../lean/AKMW/Lib/Geometry/CuspOrder.lean) | At every conformal cusp the arcs come from a real analytic function `g` as in `cusp_param`. If the cusp is a (3,2)-cusp, that is `g'''(0) ≠ 0`, the distance of the centers from the tip is of order `N^{-1/3}`, for every depth `T s_N`. |
| 776-777 | [`Geometry.double_point_distance`](../lean/AKMW/Lib/Geometry/CuspOrder.lean) | At a double point the arcs extend to analytic functions `F₁`, `F₂`. If their contact is of order two, that is `(F₂ - F₁)''(0) ≠ 0`, the distance of the centers from the tip is of order `N^{-1/4}`, for every depth `T s_N`. |
| 254-255, 776-778 | [`Geometry.three_two_cusp_gap`](../lean/AKMW/Lib/Geometry/CuspOrder.lean) | At a (3,2)-cusp the gap is `~ A y^{3/2}` with `A = -g'''(0)/3 > 0`. The hypotheses on `g` are the conclusions of `cusp_param`; `g'''(0) ≠ 0` is the definition of a (3,2)-cusp. |
| 776-778 | [`Geometry.three_two_cusp_distance`](../lean/AKMW/Lib/Geometry/CuspOrder.lean) | At a (3,2)-cusp the distance of the centers from the tip is of order `N^{-1/3}`: `N^{1/3} ∣a_N - p∣` tends to a positive constant. Here `c = ΔQ(p)`, the depth is `T s_N`, and `g` is the function of `cusp_param`, with `g'''(0) ≠ 0`. |
| 776-777 | [`Geometry.quadratic_gap_distance`](../lean/AKMW/Lib/Geometry/CuspOrder.lean) | For any quadratic gap `f_+(y) - f_-(y) ~ A y²`, at a cusp or a double point, the distance of the centers from the tip is of order `N^{-1/4}`: `N^{1/4} ∣a_N - p∣` tends to a positive constant. |
| 105 | [`Geometry.density_zero`](../lean/AKMW/Lib/Geometry/Density.lean) | `D` has density zero at `p`: `area (D ∩ B_r(p)) / r² → 0` as `r ↓ 0`. The area of `B_r(p)` is `r²`, since `dA = dx dy / π`. |
| 613-618 | [`Geometry.nearest_normal`](../lean/AKMW/Lib/Geometry/DepthPrinted.lean) | For small `δ` and every closest point `a` at depth `δ`: every nearest boundary point `b` lies on one of the two graphs, at positive height `t` with `∣t - y∣ ≤ δ`; `(a - b)/δ` is the unit normal of that graph pointing into the branch, and it differs from the horizontal direction `±τ` by at most `ε`. For a given droplet and branch, the bound on `δ` depends only on `ε`, not on `a` or `b`. |
| 640-648 | [`Geometry.sides_normal_formula`](../lean/AKMW/Lib/Geometry/DepthPrinted.lean) | For small `δ` and every closest point `a = (x, y)` at depth `δ`: each graph has a nearest boundary point `(f_±(y_±), y_±)`, with `∣y_± - y∣ ≤ δ`, and `f_±(y) - x = ± δ / √(1 + f_±'(y_±)²)` up to `δ sup_{∣t - y∣ ≤ δ} ∣f_±'(t)∣`, which is at most `ε δ`. |
| 680-685 | [`Geometry.uniformsides_bound`](../lean/AKMW/Lib/Geometry/PrintedSteps.lean) | Formula (2.21) with its error term. For `∣v∣ ≤ R` the rescaled arcs differ from the walls `±T` by at most `e_N + R sup_{∣t - y_N∣ ≤ R s_N} ∣f_±'(t)∣`, where the sequence `e_N → 0` does not depend on `R` and `v`, and the supremum tends to `0`. Here `δ = T s_N`. |
| 657-661 | [`Geometry.cusp_param`](../lean/AKMW/Lib/Geometry/CuspParam.lean) | At a conformal cusp the two arcs are `x = g(±√y)` for small `y > 0`, with `g` real analytic, `g(t) = O(t³)`, and the odd part of `g` is not identically zero near `0`. The arcs are strictly separated. |
| 657-663 | [`Geometry.cusp_set_param`](../lean/AKMW/Lib/Geometry/CuspParam.lean) | Near a conformal cusp, in a suitable frame, `D` is the tip and the region `g(√y) ≤ x ≤ g(-√y)`, `y > 0`, with `g` real analytic and `g(t) = O(t³)`. |
| 702-704 | [`Geometry.rotation_tendsto`](../lean/AKMW/Lib/Geometry/Rotation.lean) | If the angles `θ_n` place the tip on the positive imaginary axis, `e^{iθ_n} i = (p - a_n)/∣p - a_n∣`, then `e^{iθ_n} → -τ`: the axes differ from the frame `τ` by a rotation by `π + o(1)`. In particular they are asymptotically tangent. |
| 706-708 | [`Geometry.sides_range`](../lean/AKMW/Lib/Geometry/SidesRange.lean) | If `x_δ + i y_δ` is a closest point to the tip at depth `δ`, in the frame `τ`, then `∣f_±(t) - x_δ∣ ≤ (1 + o(1)) δ` for `∣t - y_δ∣ ≤ 2 δ`. |
| 437-440 | [`Limit.sigma_ball_ge_along`](../lean/AKMW/Lib/Limit/SupportBound.lean) | The lower bound that puts `p` into the support of `σ`. Let `D` be a local droplet whose rescaled sets `D_N` converge locally in area to `S_I`. If `∣S_I ∩ B_R∣ > 0`, then along particle numbers `n j → ∞`, for large `j`, `σ(B_{R s}(a)) ≥ (c/2) s² ∣D_N ∩ B_R∣ > 0`, with open discs as in the paper. |
| 1187-1189 | [`Limit.oscillation_le_local`](../lean/AKMW/Lib/Limit/GrowthSteps.lean) | Poincaré's inequality in the form used for `v_N`: the mean oscillation of a Lipschitz function on a disc is at most `8 ‖∇v‖_{L²}`, with the norm over the same disc and with respect to Lebesgue measure. The constant does not depend on the disc. |
| 1187-1190, 1214 | [`Limit.exists_vN_steps`](../lean/AKMW/Lib/Limit/GrowthSteps.lean) | The bounds for the truncated logarithms `v_N`, in both settings, for all large `N` and all polynomials of degree `< N` with `∫_D ∣P∣² e^{-NQ} dA ≤ 1`: the mean oscillation on every disc is at most `8 ‖∇v_N‖_{L²} ≤ C`, with the norm over the same disc and with respect to Lebesgue measure, and `v_N + C' ∣w - z∣²` is subharmonic for every `z` and every `C' ≥ C`. The constant `C` does not depend on `N`, the center, the angle, the polynomial or the disc. |
| 942 | [`Potential.droplet_harmonic_off`](../lean/AKMW/Lib/Potential/Printed.lean) | In the unrestricted setting `Q̂` is harmonic in `Dᶜ`. |
| 919-932 | [`Potential.jensen_display`](../lean/AKMW/Lib/Potential/Printed.lean) | The three relations of (3.5), in the unrestricted problem. For every center `z₀` and radius `r`, `2 log 2 σ(B_r(z₀)) ≤ 2 ∫_{∣w - z₀∣ < 2r} log (2r / ∣w - z₀∣) dσ(w)`. The right side is the average of `Q̂` over the circle of radius `2r` minus `Q̂(z₀)`. For `z₀ ∈ D` near `∂D` and small `r` it is at most `C r²`, uniformly in `z₀`. |
| 937-941 | [`Potential.weak_hessian_eq`](../lean/AKMW/Lib/Potential/Printed.lean) | In the unrestricted problem, near `∂D` the weak second derivative of `Q̂` exists, and `D² Q̂ = D² Q` almost everywhere on `D`; the first derivatives agree there as well. |
| 873-878 | [`Potential.energy_derivative`](../lean/AKMW/Lib/Potential/PrintedVariation.lean) | Let `E = ℂ` in the unrestricted problem and `E = D` for a local droplet, and let `ν` be a compactly supported probability measure on `E` with finite energy. (The cross term is then finite too: this is the second conclusion.) The energy of `(1 - t) σ + t ν` is finite for `0 ≤ t ≤ 1`, its derivative at `t = 0+` is `∫_E (Q(z) - 2 ∫_E log ∣z - w∣ dσ(w)) d(ν - σ)(z)`, which equals `∫_E (Q - Q̂) dν`, and it is nonnegative. |
| 888-889 | [`Potential.upperSemicontinuous_hatQ_sub`](../lean/AKMW/Lib/Potential/PrintedPotential.lean) | In the unrestricted problem `Q̂ - Q` is upper semicontinuous. |
| 888-889 | [`Potential.dense_hatQ_eq`](../lean/AKMW/Lib/Potential/PrintedPotential.lean) | In the unrestricted problem `Q̂ - Q` vanishes on a dense subset of the droplet `D`. |
| 896-898 | [`Potential.interp_lower_bound`](../lean/AKMW/Lib/Potential/PrintedPotential.lean) | In the unrestricted problem there is `ε > 0`, not depending on `λ`, such that for every finite `λ`, `Q^(λ)(Z) ≥ (1 + ε λ) log ∣Z∣² - O(1)` as `∣Z∣ → ∞`; the constant depends on `λ`. |
| 945-947 | [`Growth.mutually_absolutelyContinuous`](../lean/AKMW/Lib/Growth/MutualAC.lean) | `σ` and `1_D dA` are mutually absolutely continuous near a boundary point `p` with `ΔQ(p) > 0`. |
| 1043 | [`Growth.contDiff_dI_sq`](../lean/AKMW/Lib/Growth/DistanceSquare.lean) | `d_I²` is `C¹`. |
| 1043-1044 | [`Growth.dI_sq_second_derivative`](../lean/AKMW/Lib/Growth/DistanceSquare.lean) | `d_I²` is `C¹`, with second derivative `2 · 1_{ℝ \ I}` almost everywhere. |
| 1129-1134 | [`Growth.collar_chain`](../lean/AKMW/Lib/Growth/PrintedSteps.lean) | The bound of a weighted polynomial at a point `Z` by its mass on a disc around `Z`: the three inequalities of the display, on one disc, with the constant `e^{B/c}`, where `B` bounds the second derivative of `Q` on the disc. |
| 1123-1134 | [`Growth.collar_chain_free`](../lean/AKMW/Lib/Growth/PrintedSteps.lean) | The same bound as printed, in the unrestricted problem. For small `d` there is one constant `C`, independent of `N`, of the polynomial and of `Z`, for all large `N` and all `Z ∈ D` with `d ≤ dist(Z, ∂D) ≤ 2d`. |
| 1191-1204 | [`Growth.average_steps_along`](../lean/AKMW/Lib/Growth/PrintedSteps.lean) | Bounds for the averages of the truncated logarithms `v_N`, along particle numbers `n j → ∞`, in both settings. Let the rescaled droplets converge locally in area to `S_I`, and let `B = B_δ(z₀)` have its closure in `S_I`. With constants `C` independent of the discs and `C_B` depending on `B`, and `E_N = B ∩ D_N`: `∣E_N∣ → ∣B∣ > 0`; `∫_{E_N} v_N dA ≤ C`; `∣E_N∣ (v_N)_B ≤ ∫_{E_N} v_N dA + ∫_B ∣v_N - (v_N)_B∣ dA ≤ C_B`; `(v_N)_B ≤ C_B`; and `∣(v_N)_{B'} - (v_N)_{B''}∣ ≤ (4 / ∣B''∣) ∫_{B''} ∣v_N - (v_N)_{B''}∣ dA ≤ C` for all discs `B' ⊆ B''` with `∣B''∣ ≤ 4 ∣B'∣`. |
| 1160-1163 | [`Growth.vN_add_eq_max`](../lean/AKMW/Lib/Growth/Subharmonic.lean) | The formula `v_N + (N/2) Q̂ ∘ ζ_N = max{(N/2) Q̂ ∘ ζ_N, log (C₀⁻¹ s_N ∣P ∘ ζ_N∣)}`, at the points where `v_N` is defined by (3.22), with `log 0 = -∞`. |
| 1158-1165 | [`Growth.vN_add_subharmonic_local`](../lean/AKMW/Lib/Growth/Subharmonic.lean) | For a local droplet the function `v_N + (N/2) Q̂ ∘ ζ_N` is subharmonic on `ℂ`. |
| 1158-1165 | [`Growth.vN_add_subharmonic_free`](../lean/AKMW/Lib/Growth/Subharmonic.lean) | In the unrestricted problem, for small `d`, the function `v_N + (N/2) Q̂ ∘ ζ_N` is subharmonic off the preimage of the part of the droplet at distance at least `3d/2` from `∂D`, where `v_N` is set to zero: it is continuous there, and at most its average over every disc whose closure avoids this set. |

### [`AKMWComparator/LimitKernels`](../lean/AKMWComparator/LimitKernels/Challenge.lean): 39

| Lines | Theorem | Content |
|---|---|---|
| 1342 | [`Fourier.eJ_convex`](../lean/AKMW/Lib/Fourier/Printed.lean) | `J_0` is convex, as a function `ℝ → [0, ∞]`; the same holds for every `λ`. |
| 1342 | [`Fourier.convexOn_J`](../lean/AKMW/Lib/Fourier/Printed.lean) | `J_0` is convex and finite on `2I°` as a real function; the same holds for every `λ`. |
| 497-498 | [`Fourier.J_zero_exponent_right`](../lean/AKMW/Lib/Fourier/Endpoint.lean) | For `b = sup I < ∞` and `t ∈ 2I°`, `t < 2b`, and the exponent in `J_0` equals `2(t - 2b)x + 2b²` for `x > b`. |
| 498-499 | [`Fourier.J_zero_exponent_left`](../lean/AKMW/Lib/Fourier/Endpoint.lean) | For `a = inf I > -∞` and `t ∈ 2I°`, `t > 2a`, and the exponent in `J_0` equals `2(t - 2a)x + 2a²` for `x < a`. |
| 549-552 | [`Fourier.exists_integral_rgam_le_ratio`](../lean/AKMW/Lib/Fourier/Printed.lean) | There is `δ > 0` such that `[t - δ, t]` or `[t, t + δ]` lies in `2I` for every `t ∈ 2I°`, and then `J_∞(t) / J_1(t) ≥ ∫_0^δ γ`. |
| 817 | [`Fourier.exists_amplitude_le`](../lean/AKMW/Lib/Fourier/Printed.lean) | For `2b - u ∈ 2I°`: `H_λ(u) = e^{2b² - 2bu} / J_λ(2b - u) ≤ C_I e^{-u²/2}`. The constant depends neither on `λ` nor on `b`, and `b` may be any real number. |
| 834 | [`Fourier.ampH_zero_le`](../lean/AKMW/Lib/Fourier/Endpoint.lean) | With `b = sup I < ∞` and `L = 2(b - inf I)`: `H_0(u) ≤ 2u` on `(0, L)`. |
| 830 | [`Fourier.exists_ampH_zero_inv_sub_le`](../lean/AKMW/Lib/Fourier/Endpoint.lean) | With `b = sup I < ∞`: `H_0(u)^{-1} = 1/(2u) + O_I(1)` as `u ↓ 0`. |
| 835 | [`Fourier.tendsto_ampH_zero_div`](../lean/AKMW/Lib/Fourier/Endpoint.lean) | With `b = sup I < ∞`: `H_0(u) ∼ 2u` as `u ↓ 0`. |
| 820-822 | [`Fourier.four_mul_Kker_right_eq`](../lean/AKMW/Lib/Fourier/TailIntegral.lean) | With `b = sup I < ∞`, `L = 2(b - inf I)`, `q_λ(x) = K_λ(x, x)`: `4r e^{2λr²} q_λ(b+r) = ∫_0^{2rL} e^{-v} H_λ(v/(2r)) dv`, and the integral converges. Printed for `0 < λ < ∞`; it holds for `λ = 0` too. |
| 837-838 | [`Fourier.four_mul_sq_Kker_zero_right_eq`](../lean/AKMW/Lib/Fourier/TailIntegral.lean) | With `b = sup I < ∞`, `L = 2(b - inf I)`, `q_λ(x) = K_λ(x, x)`: `4r² q_0(b+r) = ∫_0^{2rL} e^{-v} r H_0(v/(2r)) dv`, and the integral converges. |
| 841-845 | [`Fourier.integral_Kker_self_eq_integral_freq`](../lean/AKMW/Lib/Fourier/TailIntegral.lean) | For `I = [x₀,x₁]`, `q_λ(x) = K_λ(x, x)` and every `0 ≤ λ ≤ ∞`, `∫ q_λ = ½ ∫_{2I°} J_λ(t)⁻¹ (∫ e^{2tx-x²} m_λ(x) dx) dt = ∣I∣`; all the integrals converge. |
| 1251 | [`Fourier.isComplete_transform_image`](../lean/AKMW/Lib/Fourier/Printed.lean) | `H_λ`, the set of classes in `L²(m_λ dA)` of the functions `𝓑 b` with `‖b‖_λ < ∞`, is complete, so it is a closed subspace and a Hilbert space. |
| 1272-1279 | [`Fourier.lintegral_transform_steps`](../lean/AKMW/Lib/Fourier/PrintedSteps.lean) | The three equalities behind the isometry in Lemma 3.4, for `f = 𝓑 b` with `‖b‖_λ < ∞` and `g = e^{z²/2} f`: `∫ ∣f∣² m_λ dA` equals the integral of `π⁻¹ e^{-x²} m_λ(x) ∣g(x + iy)∣²`, then `π⁻¹ ∫_{2I°} ∣b(t)∣² (∫ e^{2tx-x²} m_λ(x) dx) dt`, and then `‖b‖_λ²`. |
| 1288-1290 | [`Fourier.norm_gfun_le`](../lean/AKMW/Lib/Fourier/PrintedSteps.lean) | The growth bound (3.36) for `g = e^{z²/2} f`: `∣g(x+iy)∣ ≤ C (2+∣x∣+∣y∣)^A e^{x²-d_I(x)²}`, with the constants `C` and `A ≥ 0` of the growth bound for `f`. |
| 1291-1292 | [`Fourier.exists_continuous_tempered`](../lean/AKMW/Lib/Fourier/Equation.lean) | For an entire `f` with the growth bound of Proposition 3.3 and `g = e^{z²/2} f`: `x ↦ g(x + i·)` is continuous with values in `𝓢'(ℝ)`, with the topology of pointwise convergence on `𝓢'(ℝ)`. |
| 1292-1294 | [`Fourier.hasDerivAt_partial_fourier`](../lean/AKMW/Lib/Fourier/Equation.lean) | For an entire `f` with the growth bound of Proposition 3.3 and `g = e^{z²/2} f`: the equation `∂_x ĝ = t ĝ` for the partial Fourier transform `ĝ(x, t)` of `g` in the vertical variable, tested against `η ∈ C_c^∞`. The integrals converge. |
| 1294-1296 | [`Fourier.hasDerivAt_exp_mul_partial_fourier`](../lean/AKMW/Lib/Fourier/Equation.lean) | For an entire `f` with the growth bound of Proposition 3.3 and `g = e^{z²/2} f`: the equation `∂_x (e^{-tx} ĝ) = 0` for the partial Fourier transform `ĝ(x, t)` of `g` in the vertical variable, tested against `η ∈ C_c^∞`. The integrals converge. |
| 1300-1304 | [`Fourier.lintegral_lines_eq`](../lean/AKMW/Lib/Fourier/Lines.lean) | For `g = e^{z²/2} f`: `∫_I e^{-2x²} ∫_ℝ ∣g(x + iy)∣² dy dx = π ∫_{S_I} ∣f∣² m_λ dA`. |
| 1300-1304 | [`Fourier.lintegral_lines_le`](../lean/AKMW/Lib/Fourier/Lines.lean) | If `f` has norm at most one in `L²(m_λ dA)`, then `∫_I e^{-2x²} ∫_ℝ ∣g(x + iy)∣² dy dx ≤ π`, where `g = e^{z²/2} f`. |
| 1305 | [`Fourier.ae_partial_fourier_memLp`](../lean/AKMW/Lib/Fourier/Lines.lean) | Let `f` be entire with `∫ ∣f∣² m_λ dA ≤ 1`, and `g = e^{z²/2} f`. For almost every `x ∈ I`, `ĝ(x, ·) ∈ L²(ℝ)`. That is, `g(x + i·) ∈ L²(ℝ)`, and its Fourier transform is represented by a function `β ∈ L²(ℝ)` of the same norm. |
| 1300-1308 | [`Fourier.exists_locally_sq_integrable_spectrum`](../lean/AKMW/Lib/Fourier/Printed.lean) | Let `f` be entire with the growth bound of Proposition 3.3 and finite norm in `L²(m_λ dA)`. Then the distribution `b = ĝ(0, ·)` of (3.37) is a function in `L²_loc(ℝ)`. |
| 1386-1430 | [`Dbar.hormander_printed`](../lean/AKMW/Lib/Dbar/PrintedGeneral.lean) | The estimate of Lemma 4.1, for a subharmonic `Φ` and a smooth compactly supported `h`, with a second proof. For smooth weights it uses the same lemma as `hormander`, so it is not an independent proof; it follows the paper in the passage from smooth weights to `Φ`: monotone mollification and weak limits of the solutions. |
| 1452-1455 | [`Dbar.lintegral_remark_lt_top`](../lean/AKMW/Lib/Dbar/Remark.lean) | For every `ε > 0` and every polynomial `P`, the entire function `e^{-H_N} P` belongs to `L²(e^{-Ψ_N - ε∣z∣²} dA)`. |
| 1452-1455 | [`Dbar.degree_constraint_lost`](../lean/AKMW/Lib/Dbar/Remark.lean) | The bound on the degree is lost if `ε∣z∣²` is added to the weight. With `Ψ_N` alone, every entire function in the weighted space belongs to `𝒫_N`. With `Ψ_N + ε∣z∣²` the space contains `e^{-H_N} P` with `deg P = d` for every `d`, and it contains entire functions outside `𝒫_N`. |
| 1481 | [`Dbar.isSubharmonic_PsiN`](../lean/AKMW/Lib/Dbar/SubharmonicRep.lean) | The rescaled potential `Ψ_N` is subharmonic on `ℂ`. |
| 1534 | [`Dbar.exists_abs_hatQ_chart_sub_le`](../lean/AKMW/Lib/Dbar/PrintedAsymptotics.lean) | At infinity, `N Q̂(ζ_N(z)) = 2 N log ∣z∣ + O_N(1)`. |
| 1530-1542 | [`Dbar.power_series_argument`](../lean/AKMW/Lib/Dbar/Coeff.lean) | Let `g` be entire with `∫ ∣g∣² e^{-Ψ_N} dA < ∞`, and `e^{H_N(z)} g(z) = ∑ c_j z^j`. Then the radial integral in lines 1537-1540 is finite for some `r_N > 0`, and `c_j = 0` for all `j ≥ N - 1`. Hence `e^{H_N} g` is a polynomial of degree at most `N - 2`. |
| 1475-1477, 1497-1502 | [`Dbar.transfer_display_along`](../lean/AKMW/Lib/Dbar/PrintedSteps.lean) | The bounds of the potential `b_{N,R}` of the plate `E_{N,R}`, along particle numbers `n j → ∞`: `J = [α, β]` is a closed interval in the interior of the strip interval, `ℓ = β - α`, and `R` is large. |
| 1521-1526, 1530-1533 | [`Dbar.solution_display_along`](../lean/AKMW/Lib/Dbar/PrintedSteps.lean) | The two displays in the setting of Lemma 4.2, along `n j → ∞`, with `f = transform S b ∈ 𝒟`, `Ψ_N = PsiN …`, `Φ = Ψ_N + b_{N,R}` and `E_{N,R} = plate …`. For fixed large `R` and all large `j`, there is one `u = u_{N,R}` with `∂̄u = f ∂̄χ_R` and all three inequalities, the last integral is finite, and `h = h_{N,R}` is the entire representative of `χ_R f - u`, with finite weighted norm in both printed forms. |
| 1355 | [`Assembly.exists_LN_eq_pull`](../lean/AKMW/Lib/Assembly/KernelPrinted.lean) | For fixed `v`, the function `L^{(N)}(·, v)` belongs to `𝒫_N`, the space of rescaled polynomials. |
| 1355 | [`Assembly.integral_LN_mul_pull`](../lean/AKMW/Lib/Assembly/KernelPrinted.lean) | `L^{(N)}` is the reproducing kernel of `𝒫_N` in `L²(M_N dA)`. |
| 1597-1601 | [`Assembly.dz_dbar_diag`](../lean/AKMW/Lib/Assembly/PolarizePrinted.lean) | `∂_z^j ∂̄_w^k L(z₀, z₀) = ∂^j ∂̄^k l(z₀)` for `L(z, w) = G(z, w̄)`, `G` entire, and `l(z) = L(z, z)`; the paper takes `z₀ = 0`. |
| 1613-1617 | [`Processes.exists_orthonormalBasis_pull`](../lean/AKMW/Lib/Processes/FrameBasis.lean) | The functions `q_j = s_N (p_j ∘ ζ_N) e^{-H_N}` form an orthonormal basis of `𝒫_N` in `L²(M_N dA)`. |
| 1618-1624 | [`Processes.map_gibbs_eq_withDensity`](../lean/AKMW/Lib/Processes/JointDensity.lean) | The law of the rescaled points `z_i = e^{-iθ} (Z_i - a) / s` has the density `(1/N!) ∣det q_{j-1}(z_i)∣² ∏ M_N(z_i)` with respect to `dA^{⊗N}`. |
| 1618-1624 | [`Processes.map_gibbs_eq_withDensity_detK`](../lean/AKMW/Lib/Processes/JointDensity.lean) | The law of the rescaled points has the density `(1/N!) det L^{(N)}(z_i, z_j) ∏ M_N(z_i)` with respect to `dA^{⊗N}`. |
| 1621-1624 | [`Processes.norm_det_pull_sq`](../lean/AKMW/Lib/Processes/JointDensity.lean) | For `N` points, `∣det q_j(z_i)∣² = det L^{(N)}(z_i, z_j)`. In particular the right side is real and nonnegative. |
| 1671-1674 | [`Processes.DensityLimit.exists_janossy_law`](../lean/AKMW/Lib/Processes/JanossyTV.lean) | Under the hypotheses of `DensityLimit`: the limit Janossy densities define a probability `Q` on configurations in `E`; for large `j`, the laws in `E` differ from `Q` on every event by at most `∑_k ‖j_{N,k} - j_k‖ / k!`; hence they converge to `Q` in total variation. |
| 1676-1677 | [`Processes.DensityLimit.existsUnique_process`](../lean/AKMW/Lib/Processes/ConsistentLaws.lean) | Under the hypotheses of `DensityLimit`: the limit laws on bounded sets define one locally finite point process: there is exactly one law on the locally finite configurations in `ℂ` whose restriction to every bounded Borel set `E` is the limit law on `E`. |

## Definitions

The 107 definitions behind the 89 theorems. Files whose name starts with `Ext` belong to the comparisons with other papers.

| Definition | Meaning |
|---|---|
| [`arcSet`](../lean/AKMW/Defs/ArcSet.lean) | The closed boundary arc of a branch up to height `y₁`. |
| [`area`](../lean/AKMW/Defs/Area.lean) | `dA = dx dy / π`. |
| [`AsymptoticallyTangent`](../lean/AKMW/Defs/AsymptoticallyTangent.lean) | The angles `θ_n` make the imaginary axis asymptotically tangent to the direction `iτ`, that is `e^{iθ_n} → ±τ`. |
| [`bnormSq`](../lean/AKMW/Defs/BnormSq.lean) | `‖b‖_λ²` (line 1245), in `[0, ∞]`. |
| [`branch`](../lean/AKMW/Defs/Branch.lean) | The branch between two arcs, with tip `p` and frame `τ`, `∣τ∣ = 1`: the point with coordinates `(x, y)` is `p + τ (x + i y)`. |
| [`chart`](../lean/AKMW/Defs/Chart.lean) | `ζ_N(z) = a + s e^{iθ} z`. |
| [`ConvergesInArea`](../lean/AKMW/Defs/ConvergesInArea.lean) | Local convergence in area (line 429). |
| [`ConvergesInLaw`](../lean/AKMW/Defs/ConvergesInLaw.lean) | Convergence in law for the vague topology. |
| [`ConvergesL1Loc`](../lean/AKMW/Defs/ConvergesL1Loc.lean) | Convergence in `L¹_loc(ℂ^k)`. |
| [`ConvergesLocallyInTV`](../lean/AKMW/Defs/ConvergesLocallyInTV.lean) | Convergence in total variation of the restrictions to every bounded Borel set. |
| [`dI`](../lean/AKMW/Defs/DI.lean) | `d_I(x) = dist(x, I)`. |
| [`dbar`](../lean/AKMW/Defs/Dbar.lean) | `∂̄ = (∂_x + i ∂_y) / 2`. |
| [`DbarEq`](../lean/AKMW/Defs/DbarEq.lean) | `∂̄ u = h` as distributions on `ℂ`. |
| [`deltoid`](../lean/AKMW/Defs/Deltoid.lean) | The filled deltoid, the complement of the image of `∣ζ∣ > 1` under `ζ ↦ ζ + ζ^{-2}/2`. |
| [`detK`](../lean/AKMW/Defs/DetK.lean) | The `k`-point function of the limiting process. |
| [`DirichletEstimate`](../lean/AKMW/Defs/DirichletEstimate.lean) | The assertions of lines 1144-1176 for one polynomial `P`, with constant `C`: `v_N` is locally Lipschitz with compact support; `ρ_N` is the density of `Δ₀ Ψ_N / 2` off the preimage of `E`; the bounds `0 ≤ ρ_N ≤ C 1_{D_N}` and `Δ₀ v_N ≥ -ρ_N` of (3.24) (lines 1152-1155); the energy estimate (lines 1168-1176), with the equality of the potentials on which it rests (lines 1177-1181). |
| [`dpField`](../lean/AKMW/Defs/DpField.lean) | The potential of the example of a free double point, `doublePoint_witness`. |
| [`dpSet`](../lean/AKMW/Defs/DpSet.lean) | The droplet of the example of a free double point. |
| [`dz`](../lean/AKMW/Defs/Dz.lean) | `∂ = (∂_x - i ∂_y) / 2`. |
| [`eJ`](../lean/AKMW/Defs/EJ.lean) | `J_λ`, `0 ≤ λ ≤ ∞`, in `[0, ∞]`. |
| [`eintegral`](../lean/AKMW/Defs/Eintegral.lean) | Integral of an extended real function, `∫ f⁺ - ∫ f⁻`; it is meant for functions for which one of the two parts is finite. |
| [`elog`](../lean/AKMW/Defs/Elog.lean) | `log ∣z - w∣` with value `-∞` on the diagonal. |
| [`energy`](../lean/AKMW/Defs/Energy.lean) | The weighted energy (lines 196-198). |
| [`expWeight`](../lean/AKMW/Defs/ExpWeight.lean) | `e^{-N V}` as an extended nonnegative function. |
| [`acvK`](../lean/AKMW/Defs/ExtAcvK.lean) | The kernel `K_weak` of Akemann–Cikovic–Venker, Theorem 3(b). |
| [`aksB`](../lean/AKMW/Defs/ExtAksB.lean) | The function `b_c` of Ameur–Kang–Seo, as an entire function. |
| [`aksPhi`](../lean/AKMW/Defs/ExtAksPhi.lean) | The function `Φ_c` of Ameur–Kang–Seo, for confinement parameter `c`. |
| [`aksR`](../lean/AKMW/Defs/ExtAksR.lean) | The one-point function `R^{(c)}` of Ameur–Kang–Seo. |
| [`AmeurBound`](../lean/AKMW/Defs/ExtAmeurBound.lean) | The growth bound that defines Ameur's spaces. |
| [`ameurF`](../lean/AKMW/Defs/ExtAmeurF.lean) | Ameur's `F_a`. |
| [`ameurFh`](../lean/AKMW/Defs/ExtAmeurFh.lean) | Ameur's `F̃_a`. |
| [`ameurHsh`](../lean/AKMW/Defs/ExtAmeurHsh.lean) | Ameur's soft/hard plasma kernel. |
| [`bnK`](../lean/AKMW/Defs/ExtBnK.lean) | The bulk kernel of Byun–Noda, Theorem 1.3(i), with `a` for their `π c √p σ_MP(p)`. |
| [`bsF`](../lean/AKMW/Defs/ExtBsF.lean) | Byun and Seo, (2.8). |
| [`bsI`](../lean/AKMW/Defs/ExtBsI.lean) | Byun and Seo, (2.6). |
| [`bsK`](../lean/AKMW/Defs/ExtBsK.lean) | The kernel following Theorem 2.1 of Byun and Seo; on the diagonal it is their (2.9). |
| [`bsKhard`](../lean/AKMW/Defs/ExtBsKhard.lean) | Byun and Seo, (2.17): the kernel for two hard walls. |
| [`bsPhi`](../lean/AKMW/Defs/ExtBsPhi.lean) | Byun and Seo, (2.7). |
| [`bsR`](../lean/AKMW/Defs/ExtBsR.lean) | Byun and Seo, (2.16). |
| [`cwPsi`](../lean/AKMW/Defs/ExtCwPsi.lean) | The soft/hard function `Ψ` of Cronvall–Wennman. |
| [`edgePhi`](../lean/AKMW/Defs/ExtEdgePhi.lean) | `(2π)^{-1/2} ∫_t^∞ e^{-u²/2} du`, the function `F(t)` of line 569. |
| [`erfcC`](../lean/AKMW/Defs/ExtErfcC.lean) | `erfc z = (2/√π) ∫_z^∞ e^{-t²} dt`, along the segment from `z` to `0` and then `(0, ∞)`. |
| [`fksG`](../lean/AKMW/Defs/ExtFksG.lean) | Fyodorov, Khoruzhenko and Sommers, (8), with `ν` for the semicircular density at the base point. |
| [`hstrip`](../lean/AKMW/Defs/ExtHstrip.lean) | The horizontal strip `∣Im ζ∣ ≤ a`. |
| [`hwErf`](../lean/AKMW/Defs/ExtHwErf.lean) | The function `erf` of Hedenmalm–Wennman, with their contour from `z` to `0` to `∞`. |
| [`klyLimit`](../lean/AKMW/Defs/ExtKlyLimit.lean) | The critical limit of Krüger–Lee–Yang, with `b_c = a + √c` and `t_c = a (a + 2√c)`. |
| [`FT`](../lean/AKMW/Defs/FT.lean) | `F_T`. |
| [`FTh`](../lean/AKMW/Defs/FTh.lean) | `F_T^h`. |
| [`fieldC`](../lean/AKMW/Defs/FieldC.lean) | `Q` as a complex valued function, used where it is real valued. |
| [`fieldLap`](../lean/AKMW/Defs/FieldLap.lean) | `ΔQ(z)`, used only where `Q` is real valued and `C²`. |
| [`fourierU`](../lean/AKMW/Defs/FourierU.lean) | The unitary Fourier transform with phase `e^{-iyt}` (line 1268). |
| [`FreeSetting`](../lean/AKMW/Defs/FreeSetting.lean) | The unrestricted setting: `σ` is the equilibrium measure, `D` its support, and `Q` is `C²` in a neighborhood of `∂D` (lines 90-91, 189-201). |
| [`freq`](../lean/AKMW/Defs/Freq.lean) | `2 I° = {2u : u ∈ I°}`. |
| [`gam`](../lean/AKMW/Defs/Gam.lean) | `γ` as an entire function. |
| [`gibbs`](../lean/AKMW/Defs/Gibbs.lean) | The Gibbs measure. |
| [`gibbsDensity`](../lean/AKMW/Defs/GibbsDensity.lean) | The unnormalized Gibbs density with one-body weight `w`. |
| [`ginibre`](../lean/AKMW/Defs/Ginibre.lean) | The Ginibre kernel `G`. |
| [`HN`](../lean/AKMW/Defs/HN.lean) | The polynomial `H_N` (lines 953-956). |
| [`HasOneBranch`](../lean/AKMW/Defs/HasOneBranch.lean) | Near `p`, `D` consists of `p` and one branch (cusp, line 252). |
| [`HasTwoBranches`](../lean/AKMW/Defs/HasTwoBranches.lean) | Near `p`, `D` consists of `p` and two branches on opposite sides with the same tangent; the first one is the chosen branch (double point, lines 253-254). |
| [`hatQ`](../lean/AKMW/Defs/HatQ.lean) | The normalized logarithmic potential `Q̂` of `σ`: `Q̂(z) = 2 ∫ log ∣z - w∣ dσ(w)` plus the constant for which `∫ (Q̂ - Q) dσ = 0`; for the equilibrium measure, `Q̂ = Q` then holds `σ`-almost everywhere (lines 443-450). |
| [`interaction`](../lean/AKMW/Defs/Interaction.lean) | `∏_{i ≠ j} ∣x_i - x_j∣`, over ordered pairs; this is `∏_{j<k} ∣x_j - x_k∣²`. |
| [`interp`](../lean/AKMW/Defs/Interp.lean) | `Q^{(λ)} = Q̂ + λ (Q - Q̂)`. |
| [`IsArcPair`](../lean/AKMW/Defs/IsArcPair.lean) | One pair of arcs (lines 247-250). |
| [`IsC1BoundaryPoint`](../lean/AKMW/Defs/IsC1BoundaryPoint.lean) | `D` is, near `p`, the closure of a `C¹` domain with outward unit normal `n` (lines 101, 533). |
| [`IsC2On`](../lean/AKMW/Defs/IsC2On.lean) | `Q` is real valued and `C²` on the open set `U`. |
| [`IsClosestAtDepth`](../lean/AKMW/Defs/IsClosestAtDepth.lean) | `a` is a point of `B` closest to `p` among the points of `B` at distance `δ` from `∂D`. |
| [`IsConformalCusp`](../lean/AKMW/Defs/IsConformalCusp.lean) | A conformal cusp (Ameur, Kang, Makarov and Wennman, Section 1.4): in some disc around `p`, the complement of `D` is a Jordan domain `U`, and every conformal map of the upper half-plane onto `U` with boundary value `p` at `0` continues analytically to a neighborhood of `0`, with derivative `0` there. |
| [`IsDoublePoint`](../lean/AKMW/Defs/IsDoublePoint.lean) | A double point (Ameur, Kang, Makarov and Wennman, Section 1.4): in some disc around `p`, the complement of `D` is the union of two disjoint Jordan domains, with `p` a regular boundary point of each. |
| [`IsEquilibrium`](../lean/AKMW/Defs/IsEquilibrium.lean) | `σ` minimizes the weighted energy among compactly supported probability measures carried by `E` (lines 195-200 with `E = ℂ`; 209-210 with `E = D`). |
| [`IsFreePotential`](../lean/AKMW/Defs/IsFreePotential.lean) | Assumptions on the potential in the unrestricted problem (lines 189-194). |
| [`IsJordanDomain`](../lean/AKMW/Defs/IsJordanDomain.lean) | A Jordan domain: a bounded domain whose boundary is a Jordan curve. |
| [`IsLocalBranch`](../lean/AKMW/Defs/IsLocalBranch.lean) | A local branch of `D` at `p` (lines 118-120): a connected component of `(D ∩ closedBall p r) \ {p}` having `p` in its closure. |
| [`IsOrthonormalPoly`](../lean/AKMW/Defs/IsOrthonormalPoly.lean) | `P` is an orthonormal basis of the polynomials of degree `< N` in `L²(w dA)`. |
| [`IsRegularBoundaryPoint`](../lean/AKMW/Defs/IsRegularBoundaryPoint.lean) | `p` is a regular boundary point of `U`: near `p`, `U` is one side of a regular analytic arc through `p`. |
| [`IsStripInterval`](../lean/AKMW/Defs/IsStripInterval.lean) | A closed interval with nonempty interior, possibly unbounded. |
| [`IsSubharmonic`](../lean/AKMW/Defs/IsSubharmonic.lean) | Subharmonic functions: upper semicontinuous, locally bounded, submean on discs. |
| [`J`](../lean/AKMW/Defs/J.lean) | `J_λ` as a real number; `eJ` is finite and positive on `2I°`. |
| [`kPoint`](../lean/AKMW/Defs/KPoint.lean) | The `k`-point function of the rescaled process with respect to `dA^{⊗k}`, as the explicit marginal integral `N!/(N-k)! · s^{2k} · Z⁻¹ ∫ (Gibbs density)(ζ(z), y) dy`. |
| [`Kfree`](../lean/AKMW/Defs/Kfree.lean) | The free kernel `K_T^f`. |
| [`Khard`](../lean/AKMW/Defs/Khard.lean) | The hard kernel `K_T^h`. |
| [`Kker`](../lean/AKMW/Defs/Kker.lean) | The limiting kernel `K_λ` (lines 512-517). |
| [`LN`](../lean/AKMW/Defs/LN.lean) | The holomorphic factor `L^{(N)}` of the rescaled correlation kernel. |
| [`lap`](../lean/AKMW/Defs/Lap.lean) | `Δ = ∂∂̄ = Δ₀ / 4`. |
| [`lapPsiN`](../lean/AKMW/Defs/LapPsiN.lean) | `Δ₀ Ψ_N = (4/c) 1_{D_N} ΔQ ∘ ζ_N` (lines 985-987), `s = (N c)^{-1/2}`. |
| [`LaplacianGE`](../lean/AKMW/Defs/LaplacianGE.lean) | `Δ₀ Φ ≥ g` as distributions on the open set `U`. |
| [`Lker`](../lean/AKMW/Defs/Lker.lean) | The kernel `L_λ` (lines 1262-1265). |
| [`LocalDroplet`](../lean/AKMW/Defs/LocalDroplet.lean) | A local droplet with its measure `σ = 1_D ΔQ dA` (lines 203-216). |
| [`LocalLimit`](../lean/AKMW/Defs/LocalLimit.lean) | The conclusion shared by the limit theorems (lines 226-240, 508-522): there is a determinantal process with kernel `K`; the rescaled processes for the weights `w j` with `n j` particles, centers `a j`, scales `s j` and angles `θ j` converge to it in law and in total variation on every bounded Borel set; all `k`-point functions converge in `L¹_loc(ℂ^k)`, and locally uniformly on `U^k` (`U = ∅` claims no uniform convergence). |
| [`mLim`](../lean/AKMW/Defs/MLim.lean) | `m_λ`, `0 ≤ λ ≤ ∞`. |
| [`MN`](../lean/AKMW/Defs/MN.lean) | `M_N = e^{2 Re H_N} w_N ∘ ζ_N`, for the one-body weight `w`. |
| [`partition`](../lean/AKMW/Defs/Partition.lean) | The partition function `Z_N`. |
| [`processLaw`](../lean/AKMW/Defs/ProcessLaw.lean) | The law of the rescaled point process. |
| [`PsiLim`](../lean/AKMW/Defs/PsiLim.lean) | `Ψ(z) = ∣z∣² - 2 d_I(Re z)²`. |
| [`PsiN`](../lean/AKMW/Defs/PsiN.lean) | `Ψ_N = N Q̂ ∘ ζ_N - 2 Re H_N`. |
| [`pull`](../lean/AKMW/Defs/Pull.lean) | `f_N = s_N (P ∘ ζ_N) e^{-H_N}` (lines 1077-1080). |
| [`rescaled`](../lean/AKMW/Defs/Rescaled.lean) | The rescaled configuration `∑ δ_{z_j}`, `z_j = e^{-iθ} (Z_j - a) / s`. |
| [`rescaledSet`](../lean/AKMW/Defs/RescaledSet.lean) | The rescaled droplet `D_N`. |
| [`rhoN`](../lean/AKMW/Defs/RhoN.lean) | `ρ_N` of lines 1148-1150: the density of `Δ₀ Ψ_N / 2` off the preimage of `E`, zero elsewhere. |
| [`scale`](../lean/AKMW/Defs/Scale.lean) | `s_N = (N c)^{-1/2}`. |
| [`segField`](../lean/AKMW/Defs/SegField.lean) | The potential of the example of a disc with a segment (lines 259-265). |
| [`segSet`](../lean/AKMW/Defs/SegSet.lean) | The disc together with the segment (lines 259-265). |
| [`strip`](../lean/AKMW/Defs/Strip.lean) | The strip `S_I`. |
| [`transform`](../lean/AKMW/Defs/Transform.lean) | The transform `B b` (lines 1241-1243). |
| [`VN`](../lean/AKMW/Defs/VN.lean) | `V_N = N Q ∘ ζ_N - 2 Re H_N` (lines 959-961). |
| [`vN`](../lean/AKMW/Defs/VNTruncated.lean) | The truncated logarithm `v_N` (lines 1114-1117), set to zero on the preimage of `E` (lines 1138-1141). |
| [`weight`](../lean/AKMW/Defs/Weight.lean) | The weights `w_N` (lines 460-465). |
