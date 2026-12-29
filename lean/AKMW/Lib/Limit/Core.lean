module

public import AKMW.Lib.Limit.Seq
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Convergence of `Ψ_N` (972-1048)

The harmonic parts converge because `Ψ_N = V_N` on `D_N` (1014-1025); the limit solves
`Δ₀ Ψ = 4 · 1_{S_I}` and equals `|z|²` on a disc in the strip, and is identified by Weyl's lemma
and the identity theorem (1035-1048).
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ}

/-- `V_N → |z|²` in the setting `SeqData`. -/
theorem SeqData.VN_tendsto (H : SeqData Q σ D p c U n a θ S) :
    TendstoLocallyUniformly (fun j ↦ VN Q (n j) (a j) (scale c (n j)) (θ j))
      (fun z ↦ ‖z‖ ^ 2) atTop := by
  have h := VN_tendsto_along H.near.c2 H.mem (by rw [H.hc]; exact H.near.c_pos) H.n_tendsto
    H.a_tendsto θ
  rwa [H.hc] at h

theorem uniform_of_locallyUniform {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (h : TendstoLocallyUniformly f g atTop) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ r → |f j z - g z| ≤ ε := by
  have h1 := (tendstoLocallyUniformly_iff_forall_isCompact.1 h) _ (isCompact_closedBall 0 r)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with j hj z hz
  have := hj z (mem_closedBall_zero_iff.2 hz)
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

theorem locallyUniform_of_uniform {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (h : ∀ r : ℝ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ r → |f j z - g z| ≤ ε) :
    TendstoLocallyUniformly f g atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h R (ε / 2) (by positivity)] with j hj z hz
  have := hj z (hR z hz)
  rw [Real.dist_eq, abs_sub_comm]; linarith

/-- `Ψ_N = V_N` almost everywhere on the part of `D_N` in the preimage of `U` (989), at a fixed
`N`. -/
theorem Near.PsiN_eq_VN (H : Near Q σ D c U) {N : ℕ} (hN : 0 < N) (a : ℂ) (θ : ℝ) :
    ∀ᵐ z ∂AKMW.area, chart a (scale c N) θ z ∈ D ∩ U →
      PsiN Q σ N a (scale c N) θ z = VN Q N a (scale c N) θ z := by
  have h1 : AKMW.area {Z | ¬(Z ∈ D ∩ U → hatQ Q σ Z = Q Z)} = 0 :=
    (ae_restrict_iff' (H.measD.inter H.measurableSet)).1 H.eq
  have h2 := area_preimage_chart a (scale_pos H.c_pos hN).ne' θ h1
  have h3 : ∀ᵐ z ∂AKMW.area, (chart a (scale c N) θ z ∈ D ∩ U →
      hatQ Q σ (chart a (scale c N) θ z) = Q (chart a (scale c N) θ z)) := h2
  filter_upwards [h3] with z hz hzD
  rw [PsiN, VN, hz hzD]

/-- The harmonic parts converge, and `Ψ_N` converges uniformly on discs (1014-1037). -/
theorem SeqData.exists_limit (H : SeqData Q σ D p c U n a θ S) :
    ∃ Φ : ℂ → ℝ, ∀ r : ℝ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ r →
      |PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z - Φ z| ≤ ε := by
  classical
  have hdec : ∀ j, ∃ q : ℝ × ℂ × ℂ, 0 < n j → ∀ z, chart (a j) (scale c (n j)) (θ j) z ∈ U →
      PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z =
        subPot (resc σ (n j) (a j) (scale c (n j)) (θ j)) z + hq q z := fun j ↦ by
    by_cases hj : 0 < n j
    · obtain ⟨q, hq⟩ := exists_PsiN_eq H.near hj (a j) (θ j)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose P hP using hdec
  obtain ⟨z₀, ρ, hρ, hB⟩ := exists_closedBall_subset_strip H.strip
  set R := ‖z₀‖ + ρ with hR
  have hBR : ∀ z ∈ ball z₀ ρ, ‖z‖ < R := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub z₀ z
    rw [norm_sub_rev] at this
    linarith
  have hE : Tendsto (fun j ↦ AKMW.area (ball z₀ ρ \ rescaledSet D (a j) (scale c (n j)) (θ j)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H.area R)
      (fun _ ↦ bot_le) fun j ↦ measure_mono fun z hz ↦ ?_
    exact ⟨Or.inr ⟨hB (ball_subset_closedBall hz.1), hz.2⟩,
      mem_ball_zero_iff.2 (hBR z hz.1)⟩
  obtain ⟨P', hP'⟩ := hq_tendsto (P := P)
    (E := fun j ↦ rescaledSet D (a j) (scale c (n j)) (θ j))
    (F := fun z ↦ ‖z‖ ^ 2 - subPot (limMeas S) z) z₀ hρ hE (by
      intro ε hε
      filter_upwards [H.eventually_mem R, H.subPot_tendsto R (half_pos hε),
        uniform_of_locallyUniform H.VN_tendsto R (half_pos hε)] with j h1 h2 h3
      filter_upwards [H.near.PsiN_eq_VN h1.1 (a j) (θ j)] with z hz hzB hzE
      have hzR := (hBR z hzB).le
      have hU := h1.2 z hzR
      have e1 := hP j h1.1 z hU
      have e2 := hz ⟨hzE, hU⟩
      have e3 := h2 z hzR
      have e4 := h3 z hzR
      rw [abs_le] at e3 e4 ⊢
      constructor <;> linarith [e3.1, e3.2, e4.1, e4.2])
  refine ⟨fun z ↦ subPot (limMeas S) z + hq P' z, fun r ε hε ↦ ?_⟩
  set r' := max r 0
  have hK : 0 < 1 + r' + r' ^ 2 := by have : 0 ≤ r' := le_max_right _ _; positivity
  have hPd : ∀ᶠ j in atTop, dist (P j) P' < ε / 2 / (1 + r' + r' ^ 2) :=
    Metric.tendsto_nhds.1 hP' _ (by positivity)
  filter_upwards [H.eventually_mem r, H.subPot_tendsto r (half_pos hε), hPd] with j h1 h2 h3 z hz
  have e1 := hP j h1.1 z (h1.2 z hz)
  have e2 := h2 z hz
  have e3 : |hq (P j) z - hq P' z| ≤ ε / 2 := by
    rw [← hq_sub]
    refine (abs_hq_le _ (hz.trans (le_max_left r 0))).trans ?_
    rw [dist_eq_norm, lt_div_iff₀ hK] at h3
    linarith
  rw [e1]
  rw [abs_le] at e2 e3 ⊢
  constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]

theorem continuous_PsiLim (S : Set ℝ) : Continuous (PsiLim S) := by
  unfold PsiLim
  have := continuous_dI S
  fun_prop

/-- Two continuous functions with the same distributional Laplacian which agree on a disc are
equal (1045-1048). -/
theorem eq_of_laplacian_eq {Φ Ψ : ℂ → ℝ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (h : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, Φ z * (Laplacian.laplacian φ : ℂ → ℝ) z = ∫ z, Ψ z * (Laplacian.laplacian φ : ℂ → ℝ) z)
    {z₀ : ℂ} (hz : Φ =ᶠ[𝓝 z₀] Ψ) : Φ = Ψ := by
  have hc : Continuous (Φ - Ψ) := hΦ.sub hΨ
  have hw : TauCeti.WeaklyHarmonicOn volume (⊤ : TopologicalSpace.Opens ℂ) (Φ - Ψ) := by
    refine TauCeti.weaklyHarmonicOn_iff.2
      ⟨hc.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (φ : ℂ → ℝ) := φ.contDiff
    have h2 : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
    have h3 : ContDiff ℝ 2 (φ : ℂ → ℝ) := h1.of_le two_le_smooth
    have i1 := integrable_mul_laplacian (V := univ) hΦ.continuousOn h3 h2 (subset_univ _)
    have i2 := integrable_mul_laplacian (V := univ) hΨ.continuousOn h3 h2 (subset_univ _)
    have h4 := h φ h1 h2
    rw [← sub_eq_zero, ← integral_sub i1 i2] at h4
    rw [← h4]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp; ring)
  have hh : HarmonicOnNhd (Φ - Ψ) univ :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume)
      (Ω := (⊤ : TopologicalSpace.Opens ℂ)) hc.continuousOn).2 hw
  have ha : AnalyticOnNhd ℝ (Φ - Ψ) univ := fun z hz ↦ (hh z hz).analyticAt
  have h0 : Φ - Ψ =ᶠ[𝓝 z₀] 0 := hz.mono fun z hz ↦ by simp [hz]
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z₀) h0
  exact sub_eq_zero.1 (funext fun z ↦ this (mem_univ z))

/-- The weak Laplacian on a fixed test function converges (1036-1048). -/
theorem SeqData.tendsto_integral_lapPsiN (H : SeqData Q σ D p c U n a θ S) {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ ∫ z, lapPsiN Q D c (n j) (a j) (θ j) z * φ z) atTop
      (𝓝 (4 * ∫ z in AKMW.strip S, φ z)) := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
  set R := R₀ + 1
  have hsupp : ∀ z, z ∉ ball (0 : ℂ) R → φ z = 0 := fun z hz ↦ by
    by_contra hcon
    have := hR₀ z (subset_tsupport φ hcon)
    refine hz (mem_ball_zero_iff.2 ?_); simp only [R]; linarith
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hT := H.tendsto_density R
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hMe : Tendsto (fun j ↦ ENNReal.ofReal (2 * M) * ∫⁻ w in ball 0 R,
      ‖lapPsiN Q D c (n j) (a j) (θ j) w / 2 - limDens S w‖ₑ ∂AKMW.area) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * M)) hT
      (Or.inr ENNReal.ofReal_ne_top)
  have e1 : 4 * ∫ z in AKMW.strip S, φ z = ∫ z, 2 * limDens S z * φ z := by
    rw [← integral_const_mul, ← integral_indicator (measurableSet_strip H.strip)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ AKMW.strip S
    · simp only [limDens, indicator_of_mem hz]; ring
    · simp only [limDens, indicator_of_notMem hz]; ring
  -- work with `area`, then return to Lebesgue measure
  have key : Tendsto (fun j ↦ ∫ z, lapPsiN Q D c (n j) (a j) (θ j) z * φ z ∂AKMW.area) atTop
      (𝓝 (∫ z, 2 * limDens S z * φ z ∂AKMW.area)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMe
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [H.eventually_mem R] with j hj
    have hφia : Integrable φ AKMW.area := by
      rw [AKMW.area]; exact hφi.smul_measure ENNReal.ofReal_ne_top
    have hb : ∀ z ∈ ball (0 : ℂ) R, |lapPsiN Q D c (n j) (a j) (θ j) z| ≤ 8 := fun z hz ↦ by
      have hU := hj.2 z (mem_ball_zero_iff.1 hz).le
      rw [abs_of_nonneg (lapPsiN_nonneg H.near hU)]
      exact lapPsiN_le H.near hU
    have i1 : Integrable (fun z ↦ lapPsiN Q D c (n j) (a j) (θ j) z * φ z) AKMW.area := by
      refine Integrable.mono' (hφia.norm.const_mul 8)
        ((measurable_lapPsiN H.near.measD).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : ℂ) R
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)
      · rw [hsupp z hz]; simp
    have i2 : Integrable (fun z ↦ 2 * limDens S z * φ z) AKMW.area := by
      refine Integrable.mono' (hφia.norm.const_mul 4)
        (((measurable_limDens H.strip).const_mul 2).aestronglyMeasurable.mul
          hφ.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (limDens_nonneg S z)]
      have := limDens_le S z
      gcongr
      norm_num; linarith
    rw [eDist_eq_eNorm_sub, ← integral_sub i1 i2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hz, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : lapPsiN Q D c (n j) (a j) (θ j) z * φ z - 2 * limDens S z * φ z =
          (lapPsiN Q D c (n j) (a j) (θ j) z / 2 - limDens S z) * (2 * φ z) := by ring
      rw [e, norm_mul, norm_mul, Real.norm_ofNat, mul_comm]
      gcongr
      exact hM z
    · rw [indicator_of_notMem hz, hsupp z hz]; simp
  have h2 := key.const_mul Real.pi
  simp_rw [integral_area] at h2
  rw [e1]
  have h3 : ∀ x : ℝ, Real.pi * (Real.pi⁻¹ * x) = x := fun x ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  simpa only [h3] using h2

/-- **Lemma L3, first part** (972-1048): `Ψ_N → Ψ` locally uniformly. -/
theorem SeqData.PsiN_tendsto (H : SeqData Q σ D p c U n a θ S) :
    TendstoLocallyUniformly (fun j ↦ PsiN Q σ (n j) (a j) (scale c (n j)) (θ j))
      (PsiLim S) atTop := by
  obtain ⟨Φ, hΦ⟩ := H.exists_limit
  have hU : TendstoLocallyUniformly (fun j ↦ PsiN Q σ (n j) (a j) (scale c (n j)) (θ j)) Φ atTop :=
    locallyUniform_of_uniform hΦ
  suffices h : Φ = PsiLim S by rwa [h] at hU
  have hΦc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    have h1 := (tendstoLocallyUniformly_iff_forall_isCompact.1 hU) _
      (isCompact_closedBall 0 (‖z‖ + 1))
    have h2 : ContinuousOn Φ (closedBall 0 (‖z‖ + 1)) := by
      refine h1.continuousOn (Eventually.frequently ?_)
      filter_upwards [H.eventually_mem (‖z‖ + 1)] with j hj
      exact (continuousOn_PsiN H.near).mono fun w hw ↦ hj.2 w (mem_closedBall_zero_iff.1 hw)
    refine h2.continuousAt (closedBall_mem_nhds_of_mem ?_)
    rw [mem_ball_zero_iff]; linarith
  obtain ⟨z₀, ρ, hρ, hB⟩ := exists_closedBall_subset_strip H.strip
  refine eq_of_laplacian_eq hΦc (continuous_PsiLim S) (fun φ hφ hc ↦ ?_) (z₀ := z₀) ?_
  · -- equality of the weak Laplacians
    rw [integral_PsiLim_laplacian H.strip hφ hc]
    refine tendsto_nhds_unique ?_ (H.tendsto_integral_lapPsiN hφ.continuous hc)
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le two_le_smooth
    set L : ℂ → ℝ := Laplacian.laplacian φ with hL
    have hLi : Integrable L := hφ2.continuous_laplacian.integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian hc)
    have hconv : Tendsto (fun j ↦ ∫ z, PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z * L z) atTop
        (𝓝 (∫ z, Φ z * L z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hI : 0 ≤ ∫ z, ‖L z‖ := integral_nonneg fun z ↦ norm_nonneg _
      set δ := ε / ((∫ z, ‖L z‖) + 1) with hδ
      have hδ0 : 0 < δ := by positivity
      filter_upwards [hΦ R δ hδ0, H.eventually_mem R] with j h1 h2
      have i1 : Integrable fun z ↦ PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z * L z :=
        integrable_mul_laplacian (continuousOn_PsiN H.near) hφ2 hc fun z hz ↦ h2.2 z (hR z hz)
      have i2 : Integrable fun z ↦ Φ z * L z :=
        integrable_mul_laplacian (V := univ) hΦc.continuousOn hφ2 hc (subset_univ _)
      rw [dist_eq_norm, ← integral_sub i1 i2]
      calc _ ≤ ∫ z, δ * ‖L z‖ := by
            refine norm_integral_le_of_norm_le (hLi.norm.const_mul δ)
              (Eventually.of_forall fun z ↦ ?_)
            rw [← sub_mul, norm_mul]
            by_cases hz : z ∈ tsupport φ
            · exact mul_le_mul_of_nonneg_right (h1 z (hR z hz)) (norm_nonneg _)
            · rw [hL, laplacian_eq_zero_of_notMem hz]; simp
        _ = δ * ∫ z, ‖L z‖ := integral_const_mul _ _
        _ < δ * ((∫ z, ‖L z‖) + 1) := by gcongr; linarith
        _ = ε := by rw [hδ]; field_simp
    refine hconv.congr' ?_
    filter_upwards [H.eventually_mem R] with j hj
    exact integral_PsiN_laplacian H.near hj.1 hφ hc fun z hz ↦ hj.2 z (hR z hz)
  · -- equality on a disc in the strip
    set R := ‖z₀‖ + ρ with hR
    have hBR : ∀ z ∈ ball z₀ ρ, ‖z‖ < R := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have := norm_le_norm_add_norm_sub z₀ z
      rw [norm_sub_rev] at this
      linarith
    filter_upwards [ball_mem_nhds z₀ hρ] with z hz
    have hzS : z ∈ AKMW.strip S := hB (ball_subset_closedBall hz)
    have e0 : PsiLim S z = ‖z‖ ^ 2 := by
      rw [PsiLim, dI_eq_zero (show z.re ∈ S from hzS)]; ring
    rw [e0]
    by_contra hcon
    set F : ℂ → ℝ := fun w ↦ |Φ w - ‖w‖ ^ 2| with hF
    have hFc : Continuous F := by fun_prop
    have hFz : 0 < F z := abs_pos.2 (sub_ne_zero.2 hcon)
    set ε := F z / 4 with hε
    have hε0 : 0 < ε := by positivity
    set W := ball z₀ ρ ∩ {w | 3 * ε < F w} with hW
    have hWo : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const hFc)
    have hWp : 0 < AKMW.area W := area_pos_of_isOpen hWo ⟨z, hz, by
      change 3 * ε < F z; rw [hε]; linarith⟩
    obtain ⟨j, h1, h2, h3, h4⟩ := (((H.area R).eventually_lt_const hWp).and
      ((hΦ R ε hε0).and ((uniform_of_locallyUniform H.VN_tendsto R hε0).and
        (H.eventually_mem R)))).exists
    refine h1.not_ge ((measure_mono_ae ?_).trans le_rfl)
    filter_upwards [H.near.PsiN_eq_VN h4.1 (a j) (θ j)] with w hw hwW
    have hwR := hBR w hwW.1
    refine ⟨Or.inr ⟨hB (ball_subset_closedBall hwW.1), fun hwD ↦ ?_⟩, mem_ball_zero_iff.2 hwR⟩
    have e1 := hw ⟨hwD, h4.2 w hwR.le⟩
    have e2 := h2 w hwR.le
    have e3 := h3 w hwR.le
    have e4 : 3 * ε < |Φ w - ‖w‖ ^ 2| := hwW.2
    rw [e1, abs_sub_comm] at e2
    have := abs_sub_le (Φ w) (VN Q (n j) (a j) (scale c (n j)) (θ j) w) (‖w‖ ^ 2)
    linarith

end AKMW.Limit

end
