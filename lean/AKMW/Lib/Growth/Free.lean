module

public import AKMW.Lib.Growth.Collar

/-!
# The Dirichlet estimate in the unrestricted problem (paper 1119-1181)

The truncated logarithm vanishes on the collar `d ≤ dist(Z, ∂D) ≤ 2d` of `D`, so it can be set to
zero on the part `dist(Z, ∂D) ≥ 3d/2` of `D`, where `σ` may be singular.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- (1123-1124): the `3d`-neighborhood of `∂D` lies in the set where `Q` is `C²`, for small `d`. -/
theorem exists_collar_width (h : FreeSetting Q σ D) (hp : p ∈ frontier D) :
    ∃ U, IsC2On Q U ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d < d₀, 0 < d → ∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧
      ∀ Z, infDist Z (frontier D) ≤ 3 * d → Z ∈ K := by
  obtain ⟨U, hU, hC⟩ := h.smooth
  have hfr : IsCompact (frontier D) :=
    h.isCompact.of_isClosed_subset isClosed_frontier h.isCompact.isClosed.frontier_subset
  obtain ⟨δ, hδ, hsub⟩ := hfr.exists_cthickening_subset_open hC.1 hU
  refine ⟨U, hC, δ / 3, by positivity, fun d hd hd0 ↦ ⟨cthickening (3 * d) (frontier D),
    hfr.cthickening, (cthickening_mono (by linarith) _).trans hsub, fun Z hZ ↦ ?_⟩⟩
  obtain ⟨V, hV, hVd⟩ := hfr.exists_infDist_eq_dist ⟨p, hp⟩ Z
  exact mem_cthickening_of_dist_le Z V _ _ hV (hVd ▸ hZ)

/-- (1123-1137): for large `C₀` the function under the logarithm is at most `1` on the collar. -/
theorem exists_amp_le_one (h : FreeSetting Q σ D) (hp : p ∈ frontier D) {c : ℝ} (hc : 0 < c) :
    ∃ U, IsC2On Q U ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ →
      (∀ Z, infDist Z (frontier D) ≤ 3 * d → Z ∈ U) ∧
      ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ → ∀ᶠ N : ℕ in atTop, ∀ P : Polynomial ℂ,
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        ∀ Z ∈ D, d ≤ infDist Z (frontier D) → infDist Z (frontier D) ≤ 2 * d →
          amp Q σ C₀ N (scale c N) P Z ≤ 1 := by
  obtain ⟨U, hC, d₀, hd₀, hd⟩ := exists_collar_width h hp
  refine ⟨U, hC, d₀, hd₀, fun d hd0 hdd ↦ ?_⟩
  obtain ⟨K, hK, hKU, hKd⟩ := hd d hdd hd0
  refine ⟨fun Z hZ ↦ hKU (hKd Z hZ), ?_⟩
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)) U :=
    (hC.2.2.fderiv_of_isOpen hC.1 (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hC.1
      (by norm_num)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (f := fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)) (hD2.mono hKU)
  refine ⟨Real.exp (|B| / c), Real.one_le_exp (by positivity), fun C₀ hC₀ ↦ ?_⟩
  have hC₁ : 1 ≤ C₀ := (Real.one_le_exp (by positivity)).trans hC₀
  have hC0 : 0 < C₀ := by linarith
  filter_upwards [eventually_gt_atTop 0, (tendsto_scale hc).eventually (gt_mem_nhds hd0)]
    with N hN hsd P hP Z hZ hZ1 hZ2
  have hs := scale_pos hc hN
  have hball : ball Z (scale c N) ⊆ K := fun W hW ↦ hKd W (by
    have h1 := infDist_le_infDist_add_dist (s := frontier D) (x := W) (y := Z)
    rw [mem_ball] at hW
    linarith)
  have h1 := collar_le (B := |B|) hC hs (mul_scale_sq hc hN)
    (ball_subset_of_infDist hZ (hsd.le.trans hZ1)) (hball.trans hKU)
    (fun w hw ↦ (hB w (hball hw)).trans (le_abs_self B)) hP
  have hQ : hatQ Q σ Z = Q Z := (h.density_on hC).1 Z ⟨hZ, hKU (hKd Z (by linarith))⟩
  have h2 : amp Q σ C₀ N (scale c N) P Z ^ 2 =
      (C₀⁻¹) ^ 2 * (scale c N ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (Q Z).toReal))) := by
    rw [amp, mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, hQ]
    have : ((2 : ℕ) : ℝ) * (-(N * (Q Z).toReal) / 2) = -(N * (Q Z).toReal) := by
      push_cast; ring
    rw [this]; ring
  have h3 : amp Q σ C₀ N (scale c N) P Z ^ 2 ≤ 1 := by
    rw [h2, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    refine (h1.trans hC₀).trans ?_
    nlinarith
  exact (sq_le_one_iff₀ (amp_nonneg hC0 hs Z)).1 h3

/-- (1138-1141): the points of `D` at distance more than `d` from `∂D` are a neighborhood of the
deep part. -/
theorem isOpen_inner {d : ℝ} (hd : 0 < d) :
    IsOpen {Z ∈ D | d < infDist Z (frontier D)} := by
  have h1 : {Z ∈ D | d < infDist Z (frontier D)} =
      interior D ∩ {Z | d < infDist Z (frontier D)} := by
    ext Z
    refine ⟨fun hZ ↦ ⟨?_, hZ.2⟩, fun hZ ↦ ⟨interior_subset hZ.1, hZ.2⟩⟩
    by_contra hcon
    have h2 : Z ∈ frontier D := ⟨subset_closure hZ.1, hcon⟩
    have h3 : d < infDist Z (frontier D) := hZ.2
    rw [infDist_zero_of_mem h2] at h3
    linarith
  rw [h1]
  exact isOpen_interior.inter (isOpen_lt continuous_const (continuous_infDist_pt _))

/-- S2 in the unrestricted problem (1112-1176). -/
theorem dirichlet_free (h : FreeSetting Q σ D) (hp : p ∈ frontier D) {c : ℝ} (hc : 0 < c) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        (∀ z, chart a (scale c N) θ z ∈ D →
          d ≤ infDist (chart a (scale c N) θ z) (frontier D) →
          infDist (chart a (scale c N) θ z) (frontier D) ≤ 2 * d →
          vN Q σ ∅ C₀ N a (scale c N) θ P z = 0) ∧
        DirichletEstimate Q σ D (deep D d) c C₀ C N a θ P := by
  obtain ⟨U, hC, d₀, hd₀, hd⟩ := exists_amp_le_one h hp hc
  refine ⟨d₀, hd₀, fun d hd0 hdd ↦ ?_⟩
  obtain ⟨hU, C₁, hC₁, hC₁'⟩ := hd d hd0 hdd
  refine ⟨C₁, hC₁, fun C₀ hC₀ ↦ ?_⟩
  obtain ⟨M, hM, H⟩ := h.region hC (d := d) fun Z _ hZ ↦ hU Z (by linarith)
  have hC1 : 1 ≤ C₀ := hC₁.trans hC₀
  refine ⟨2 * M / c + 1, by positivity, ?_⟩
  filter_upwards [hC₁' C₀ hC₀, eventually_gt_atTop 0] with N hamp hN a θ P hP hP1
  refine ⟨fun z hz h1 h2 ↦ vN_eq_zero (by linarith) (scale_pos hc hN) fun _ ↦
    hamp P hP1 _ hz h1 h2, ?_⟩
  refine dirichletEstimate (G := {Z ∈ D | d < infDist Z (frontier D)}) H hc hN hC1
    ⟨isOpen_inner hd0, fun Z hZ ↦ ⟨hZ.1, ?_⟩, fun Z hZ ↦ ?_⟩ hP a θ
  · have h1 : 3 * d / 2 ≤ infDist Z (frontier D) := hZ.2
    show d < infDist Z (frontier D)
    linarith
  · have h1 : infDist Z (frontier D) < 3 * d / 2 := by
      by_contra hcon
      exact hZ.2 ⟨hZ.1.1, not_lt.1 hcon⟩
    exact hamp P hP1 Z hZ.1.1 hZ.1.2.le (by linarith)

end AKMW.Growth

end
