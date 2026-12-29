# Errata and deviations

This page lists where the Lean statements and proofs differ from the printed text, and why. An *erratum* is a printed assertion that is false. A *deviation* is a deliberate difference that is not an error of the source: a reading of text that leaves a choice open, or a different proof of the same statement.

Sources:

- **[R]** M. Rosenzweig, *Strip universality at cusps and double points of planar Coulomb gases*, Hexagon 2612.10541, version 1. Line numbers (l.) refer to the text that was formalized, [`paper/tex/AKMW_Final.tex`](../paper/tex/AKMW_Final.tex). The published TeX has the same mathematical text; [`paper/README.md`](../paper/README.md) lists the differences and how the line numbers shift. Numbers of theorems and equations are those of the published PDF.
- **[AKMW]** Y. Ameur, N.-G. Kang, N. Makarov, A. Wennman, *Scaling limits of random normal matrix processes at singular boundary points*, J. Funct. Anal. 278 (2020), 108340. Only the definitions of Section 1.4 are used, in the version arXiv:1510.08723v3.
- **[FH]** P. J. Forrester, G. Honner, *Exact statistical properties of the zeros of complex random polynomials*, J. Phys. A 32 (1999), 2961-2981. Only formula (5.38) is used, in the version arXiv:cond-mat/9812388.

| Source | Errata | Deviations |
|---|---|---|
| [R] | 0, and one sentence clarified by the author | 9 in statements, 16 in proofs |
| [AKMW], Section 1.4 | 1 misprint | 0 |
| [FH], (5.38) | 1 formula with misprints | 0 |

No numbered result of [R] had to be changed or weakened. No result of [AKMW] or [FH] is put in doubt.

## [R]

### A clarified sentence

Lines 888-894 first treat the unrestricted problem: `Q̂ ≥ Q` on `D`, with equality almost everywhere on `D`, and `Q̂` is bounded from below and locally bounded from above. Then they say (l. 893-894):

> For a local droplet, the same assertions and continuity follow from (1.12).

If "the same assertions" includes `Q̂ ≥ Q` on `D`, the sentence is false. In the example of a disc with a segment (l. 259-265), `Q̂(0) = 1 + 2 log 2 < 4 = Q(0)`. The author has clarified that only the bounds are meant:

> For a local droplet, the same bounds and continuity follow from (1.12).

This is what [`hatQ_bounds`](../lean/AKMW/Frozen/HatQBounds.lean) proves. Neither the paper nor the formal proofs use the wider reading. The clarification is not part of the published text, and the files in [`paper`](../paper) are unchanged.

### Deviations in statements

1. **l. 101, regular point.** The boundary is `C¹` near the point, as in l. 533. This is more general than the analytic arc of [AKMW] ([`regular_count`](../lean/AKMW/Frozen/RegularCount.lean)).
2. **l. 117-124, the centers.** `a_N` is a closest point at depth `T s_N` for all sufficiently large `N`. That closest points exist is part of Lemma 2.2 ([`depth`](../lean/AKMW/Frozen/Depth.lean)).
3. **l. 126-128, asymptotically tangent.** The tangent is a line without orientation: the rotation satisfies `e^{2iθ_N} → τ²`. The kernels of Theorem 1.1 do not change under a rotation by `π`.
4. **l. 196-198, the energy.** It is an integral with values in the extended reals, with `log 0 = -∞`. The two parts that could give `∞ - ∞` are finite ([`energy_parts_finite`](../lean/AKMW/Frozen/EnergyPartsFinite.lean), [`energy_parts_finite_local`](../lean/AKMW/Frozen/EnergyPartsFiniteLocal.lean)).
5. **l. 220-221, cusp and double point.** The definitions of [AKMW], Section 1.4, with the misprint described below corrected. Theorem 1.1 is also proved directly under the hypothesis (1.15) on the arcs ([`singular_free`](../lean/AKMW/Frozen/SingularFree.lean), [`singular_hard`](../lean/AKMW/Frozen/SingularHard.lean)).
6. **l. 306-308, the strip of Ameur and Byun.** Their strip is open and the one of this paper is closed. The one-point functions are compared off the two boundary lines ([`ameurByun_onePoint`](../lean/AKMW/Frozen/AmeurByunOnePoint.lean)).
7. **l. 478, "diverges logarithmically".** With the other particles fixed, the integral over one particle grows like a positive constant times `log R` ([`weight_zero_asymp`](../lean/AKMW/Frozen/WeightZeroAsymp.lean)). The full partition function is infinite ([`partition_zero`](../lean/AKMW/Frozen/PartitionZero.lean)).
8. **l. 1607-1612, the `k`-point function.** It is the explicit marginal integral, defined at every point. That it is the density of the `k`-th factorial moment measure is the theorem [`kPoint_density`](../lean/AKMW/Frozen/KPointDensity.lean).
9. **l. 1676-1688, the limiting process.** Its existence is part of Theorem 2.1, as in the paper. Its uniqueness is a separate theorem ([`process_unique`](../lean/AKMW/Frozen/ProcessUnique.lean)). Existence is not claimed for intervals that do not arise as limits in Theorem 2.1.

### Deviations in proofs

The formal proofs follow the structure of the paper. In the places below they take another route. The assertions made on the printed route are then proved as theorems of their own, listed in the last column, so that the formalization contains them too. They are not used by the proof of the numbered result unless the table says so.

| # | Place in [R] | Formal proof | Printed assertions |
|---|---|---|---|
| 1 | Lemma 2.2, l. 612-648 | the distance to the arcs is estimated directly, without the normals at the nearest points | [`nearest_normal`](../lean/AKMW/Lib/Geometry/DepthPrinted.lean), [`sides_normal_formula`](../lean/AKMW/Lib/Geometry/DepthPrinted.lean), [`one_sided_move`](../lean/AKMW/Lib/Geometry/PrintedSteps.lean) |
| 2 | Section 2.1, l. 435-441 | `p ∈ supp σ` without a rate | the lower bound for `σ(B(a_N, R s_N))`: [`sigma_ball_ge_along`](../lean/AKMW/Lib/Limit/SupportBound.lean) |
| 3 | Section 2.3, l. 720-742 | the kernels and weights are dilated, and the convergence of the processes is proved again | dilation of the limiting process, in total variation: [`convergesLocallyInTV_dilate`](../lean/AKMW/Lib/Processes/DilateLimit.lean), [`localLimit_div`](../lean/AKMW/Lib/Processes/DilateLocalLimit.lean) |
| 4 | Corollary 2.4, l. 811-847 | the same Laplace integral, with the amplitude `e^{-2bu}/J_λ(2b - u)` and a general limit theorem for Laplace integrals | the formulas for `H_λ`: [`Kker_right_eq_ampH`](../lean/AKMW/Lib/Fourier/TailIntegral.lean), [`four_mul_Kker_right_eq`](../lean/AKMW/Lib/Fourier/TailIntegral.lean), [`four_mul_sq_Kker_zero_right_eq`](../lean/AKMW/Lib/Fourier/TailIntegral.lean); their limits, deduced from the corollary: [`tendsto_integral_exp_mul_ampH_div`](../lean/AKMW/Lib/Fourier/TailIntegral.lean), [`tendsto_integral_exp_mul_ampH_zero_div`](../lean/AKMW/Lib/Fourier/TailIntegral.lean); the behavior of `H_0`: [`exists_ampH_zero_inv_sub_le`](../lean/AKMW/Lib/Fourier/Endpoint.lean), [`ampH_zero_le`](../lean/AKMW/Lib/Fourier/Endpoint.lean), [`tendsto_ampH_zero_div`](../lean/AKMW/Lib/Fourier/Endpoint.lean); the mass: [`integral_Kker_self_eq_integral_freq`](../lean/AKMW/Lib/Fourier/TailIntegral.lean) |
| 5 | Lemma 3.2, l. 992-1050 | the subtracted potentials and the coefficients of the harmonic part converge directly, along the whole sequence | the bounds and the compactness: [`potential_bound`](../lean/AKMW/Lib/Limit/HarmonicPart.lean), [`harmonic_part_along`](../lean/AKMW/Lib/Limit/HarmonicPart.lean), [`uniform_W2q`](../lean/AKMW/Frozen/UniformW2q.lean), [`subsequence_along`](../lean/AKMW/Lib/Limit/Compactness.lean). The last is deduced from the convergence, not from the `W^{2,q}` bound |
| 6 | Proposition 3.3, l. 1123-1157, 1168-1181 | the equation of the weighted polynomial off its zeros is tested with Lipschitz functions; `v_N` is not mollified | [`dirichlet_free`](../lean/AKMW/Frozen/DirichletFree.lean) (used), [`dirichlet_local`](../lean/AKMW/Frozen/DirichletLocal.lean) (not used itself; the proof uses the lemma [`dirichletEstimate`](../lean/AKMW/Lib/Growth/Estimate.lean), from which it follows) |
| 7 | Proposition 3.3, l. 1158-1166 | `Δ₀ v_N ≥ -ρ_N` follows from the same equation | the maximum formula and its subharmonicity: [`vN_add_eq_max`](../lean/AKMW/Lib/Growth/Subharmonic.lean), [`vN_add_subharmonic`](../lean/AKMW/Lib/Growth/Subharmonic.lean), [`vN_add_subharmonic_local`](../lean/AKMW/Lib/Growth/Subharmonic.lean), [`vN_add_subharmonic_free`](../lean/AKMW/Lib/Growth/Subharmonic.lean) |
| 8 | Proposition 3.3, l. 1184-1229 | the same chain of averages, with the gradient bounded over the whole plane, and with `∣B∣ ≤ 2 ∣B ∩ D_N∣` for large `N` instead of the limit; for the norm of the limit only the inequality is used | [`exists_vN_steps`](../lean/AKMW/Lib/Limit/GrowthSteps.lean), [`average_steps_along`](../lean/AKMW/Lib/Growth/PrintedSteps.lean), [`tendsto_local_mass_along`](../lean/AKMW/Lib/Limit/LocalMass.lean) |
| 9 | Lemma 3.4, l. 1287-1299 | contour shift against test functions | the continuity with values in `𝓢'(ℝ)`: [`exists_continuous_tempered`](../lean/AKMW/Lib/Fourier/Equation.lean); the equations, tested against `C_c^∞` functions: [`hasDerivAt_partial_fourier`](../lean/AKMW/Lib/Fourier/Equation.lean), [`hasDerivAt_exp_mul_partial_fourier`](../lean/AKMW/Lib/Fourier/Equation.lean). The integrated identity is proved first and then differentiated |
| 10 | Lemma 3.4 and Section 3.3, l. 1272-1279, 1300-1351 | the left endpoint is treated directly; finiteness is proved first for infinite confinement; inversion on one line; density by inner regularity instead of truncation to intervals | [`exists_locally_sq_integrable_spectrum`](../lean/AKMW/Lib/Fourier/Printed.lean), [`convexOn_J`](../lean/AKMW/Lib/Fourier/Printed.lean). In l. 1272-1279 ([`lintegral_transform_steps`](../lean/AKMW/Lib/Fourier/PrintedSteps.lean)) the middle equality is deduced from the other two and the isometry; the paper argues in the other order |
| 11 | Lemma 4.1, l. 1398-1430 | only the dual inequality is passed to the limit, and the representation theorem is applied once | [`normW_adj_sq`](../lean/AKMW/Lib/Dbar/PrintedAdjoint.lean), [`radial_approximation`](../lean/AKMW/Lib/Dbar/RadialMoll.lean), [`exists_solutions_weak_limit`](../lean/AKMW/Lib/Dbar/PrintedGeneral.lean), [`hormander_printed`](../lean/AKMW/Lib/Dbar/PrintedGeneral.lean). The last follows the paper in the passage from smooth weights to `Φ`; for smooth weights it uses the same lemma as the formal proof of Lemma 4.1 |
| 12 | Lemma 4.2, l. 1480-1541 | one-sided bounds and a mean value inequality instead of two-sided asymptotics and a power series; the solution `u` of the d-bar equation is not taken from Lemma 4.1 as stated but from [`exists_dbarEq_of_laplacianGE`](../lean/AKMW/Lib/Dbar/Hormander.lean), the same estimate for a locally bounded `Φ` with `Δ₀Φ ≥ 0` in the sense of distributions, so that `Φ` need not be shown to be subharmonic at every point | [`tendstoUniformlyOn_fieldLap_chart`](../lean/AKMW/Lib/Dbar/PrintedAsymptotics.lean), [`continuous_transfer`](../lean/AKMW/Lib/Dbar/TransferCont.lean), [`eventually_isSubharmonic`](../lean/AKMW/Lib/Dbar/SubharmonicRep.lean), [`power_series_argument`](../lean/AKMW/Lib/Dbar/Coeff.lean) |
| 13 | Sections 3.3 and 4.2, l. 1354-1367, 1570-1604 | the inequalities on the diagonal are used directly, then an identity theorem | [`exists_LN_eq_pull`](../lean/AKMW/Lib/Assembly/KernelPrinted.lean), [`limsup_diagN_eq`](../lean/AKMW/Lib/Assembly/KernelPrinted.lean), [`tendsto_wnorm_cutoff`](../lean/AKMW/Lib/Assembly/KernelPrinted.lean), [`dz_dbar_diag`](../lean/AKMW/Lib/Assembly/PolarizePrinted.lean) |
| 14 | Section 4.3, l. 1607-1633 | integration in the original coordinates | [`exists_orthonormalBasis_pull`](../lean/AKMW/Lib/Processes/FrameBasis.lean), [`map_gibbs_eq_withDensity`](../lean/AKMW/Lib/Processes/JointDensity.lean), [`map_gibbs_eq_withDensity_detK`](../lean/AKMW/Lib/Processes/JointDensity.lean), [`norm_det_pull_sq`](../lean/AKMW/Lib/Processes/JointDensity.lean) |
| 15 | Section 4.3, l. 1651-1674 | convergence in total variation from the series over events | the Janossy densities define a probability measure, and the estimate gives the convergence: [`DensityLimit.exists_janossy_law`](../lean/AKMW/Lib/Processes/JanossyTV.lean) |
| 16 | Section 4.3, l. 1684-1688 | convergence in law from total variation on discs | convergence of the Laplace functionals: [`laplace_functional_tendsto`](../lean/AKMW/Frozen/LaplaceFunctionalTendsto.lean) |

The paper makes further assertions in passing, which the proofs of the numbered results do not need, for example that adding `ε|z|²` to the weight would destroy the bound on the degree (l. 1452-1455, [`degree_constraint_lost`](../lean/AKMW/Lib/Dbar/Remark.lean)). They are proved as separate theorems as well, except for the remarks named [below](#what-is-not-formalized). The [table of passages](PASSAGES.md) shows the theorems for each passage and each displayed formula.

## [AKMW], Section 1.4

In the definition of a cusp, the conformal map goes onto "`D \ U`". A few lines later the same map goes to `U`, the unbounded component of the complement, and the definitions of a regular point and of a double point use `D \ S`. Here `D \ U` is read as `D \ S`. This is a reading of a misprint, not a correction by the authors.

## [FH], formula (5.38)

The formula prints `ρ` where `πρ` is meant (their (5.39) has `πρ`), `x` for `y` in the exponent, and no `dt`. [`forresterHonner_zero`](../lean/AKMW/Frozen/ForresterHonnerZero.lean) uses the corrected formula.

## What is not formalized

- **Theorems of other papers.** Where the paper compares its kernels with those of another paper, Lean proves that the explicit formulas agree, up to the stated change of variables, phase or constant. The formula of the other paper is written out as a definition. That the other paper proves convergence to it, and under which hypotheses, is not formalized. No proof uses it: these comparisons are conclusions, not assumptions.
- **Five papers without a comparison.** The paper cites Forrester and Smith (1982), Forrester, Jancovici and Smith (1983), Smith (1982), and Jancovici (1981, 1984) (l. 323-326, 568-572, 784-786). Their formulas are not compared. The value `log 2` and the decay for which some of them are cited are proved for the kernels of this paper ([`edge_values`](../lean/AKMW/Frozen/EdgeValues.lean), [`tail_zero`](../lean/AKMW/Frozen/TailZero.lean)).
- **Attributions and description.** Statements about who proved or observed something, comparisons of methods, and the outlines of the proofs.
- **Cautionary remarks.** Remarks that something may happen or that an argument would not suffice: `V_N - Ψ_N = o(1)` does not suffice (l. 1056-1058), `σ` may be singular in the interior of `D` (l. 1119-1120), a distinction matters if `ΔQ` vanishes on a set of positive area (l. 1180-1181), the hypothesis of Lemma 4.1 need not hold for `Ψ_N` itself (l. 1451-1452). No proof depends on them.
- **An explicit free cusp.** Theorem 1.1 covers cusps with free confinement, but no explicit example of such a potential is included. There are explicit examples of a double point in the unrestricted problem ([`doublePoint_witness`](../lean/AKMW/Frozen/DoublePointWitness.lean)) and of a local droplet with a cusp ([`cusp_witness`](../lean/AKMW/Frozen/CuspWitness.lean)).
