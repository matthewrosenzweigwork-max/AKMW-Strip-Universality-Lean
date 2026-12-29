module

public import AKMW.Lib.Limit.Newton
public import AKMW.Lib.Limit.WeakLap
public import TauCeti.Analysis.InnerProductSpace.Harmonic.WeakInteriorLp
public import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# The interior `W^{2,q}` estimate (1028-1034)

`Ψ` with bounded distributional Laplacian `f` on the disc of radius `2R` is a harmonic function
minus the logarithmic potential of `f`. The first is bounded with its derivatives on the disc of
radius `R` by its `L¹` norm, the second by `Newton.lean`.
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace
open scoped ENNReal NNReal

public section

namespace AKMW.Limit

/-- The open disc of radius `r` as a bundled open set. -/
@[expose] noncomputable def disc (r : ℝ) : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) r, isOpen_ball⟩

variable {R : ℝ}

/-- Interior bounds for weakly harmonic functions up to order two. -/
theorem exists_harmonic_bound (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ h : ℂ → ℝ, TauCeti.WeaklyHarmonicOn volume (disc (2 * R)) h →
      IntegrableOn h (ball 0 (2 * R)) →
      ∃ v : ℂ → ℝ, HarmonicOnNhd v (ball 0 (2 * R)) ∧
        h =ᵐ[volume.restrict (ball 0 (2 * R))] v ∧ ∀ x ∈ ball (0 : ℂ) R,
          ‖v x‖ ≤ C * ∫ z in ball 0 (2 * R), ‖h z‖ ∧
          ‖fderiv ℝ v x‖ ≤ C * ∫ z in ball 0 (2 * R), ‖h z‖ ∧
          ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C * ∫ z in ball 0 (2 * R), ‖h z‖ := by
  obtain ⟨C₁, h1⟩ :=
    TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq_norm_and_norm_fderiv_le_integral_norm
    (F := ℝ) (μ := volume) (Ω := disc (2 * R)) (0 : ℂ) (r := 3 / 2 * R) (R := 2 * R)
    (by linarith) subset_rfl
  obtain ⟨C₂, h2⟩ := TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (F := ℂ →L[ℝ] ℝ) (μ := (volume : Measure ℂ)) (0 : ℂ) (r := R) (R := 3 / 2 * R) (by linarith)
  let A : ℝ≥0 := (volume (ball (0 : ℂ) (3 / 2 * R))).toNNReal
  refine ⟨C₁ + C₂ * (C₁ * A), fun h hh hi ↦ ?_⟩
  obtain ⟨v, hv, hae, hb⟩ := h1 hh hi
  have hsub : closedBall (0 : ℂ) (3 / 2 * R) ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith)
  have hsub' : ball (0 : ℂ) (3 / 2 * R) ⊆ ball 0 (2 * R) := ball_subset_closedBall.trans hsub
  have hdv : HarmonicOnNhd (fderiv ℝ v) (ball 0 (2 * R)) := hv.fderiv
  have hdi : IntegrableOn (fderiv ℝ v) (ball 0 (3 / 2 * R)) :=
    ((hdv.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hI0 : 0 ≤ ∫ z in ball 0 (2 * R), ‖h z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  set I := ∫ z in ball 0 (2 * R), ‖h z‖
  have h3 : ∫ z in ball 0 (3 / 2 * R), ‖fderiv ℝ v z‖ ≤ C₁ * I * A := by
    have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := C₁ * I)
      (f := fun z ↦ ‖fderiv ℝ v z‖) (measure_ball_lt_top (x := (0 : ℂ)) (r := 3 / 2 * R))
      fun z hz ↦ by
        rw [norm_norm]; exact (hb z (ball_subset_closedBall hz)).2
    exact (le_abs_self _).trans h4
  refine ⟨v, hv, hae, fun x hx ↦ ?_⟩
  have hx' : x ∈ closedBall (0 : ℂ) (3 / 2 * R) := by
    rw [mem_ball_zero_iff] at hx; rw [mem_closedBall_zero_iff]; linarith
  have hle : (C₁ : ℝ) * I ≤ ((C₁ + C₂ * (C₁ * A) : ℝ≥0) : ℝ) * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI0
    exact_mod_cast le_self_add
  refine ⟨(hb x hx').1.trans hle, (hb x hx').2.trans hle, ?_⟩
  calc _ ≤ C₂ * ∫ z in ball 0 (3 / 2 * R), ‖fderiv ℝ v z‖ :=
        (h2 (hdv.mono hsub') hdi x (ball_subset_closedBall hx)).2
    _ ≤ C₂ * (C₁ * I * A) := by gcongr
    _ = ((C₂ * (C₁ * A) : ℝ≥0) : ℝ) * I := by push_cast; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hI0
        exact_mod_cast le_add_self

/-- `Ψ` has the bounded distributional Laplacian `f` on the disc of radius `2R`. -/
structure Problem (R : ℝ) (Ψ f : ℂ → ℝ) : Prop where
  cont : ContinuousOn Ψ (ball 0 (2 * R))
  int : IntegrableOn Ψ (ball 0 (2 * R))
  meas : Measurable f
  bdd : ∃ M, ∀ z ∈ ball (0 : ℂ) (2 * R), |f z| ≤ M
  eq : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (2 * R) →
    ∫ z, Ψ z * (Laplacian.laplacian φ : ℂ → ℝ) z = ∫ z, f z * φ z

variable {Ψ f : ℂ → ℝ}

theorem Problem.source (H : Problem R Ψ f) : Source (2 * R) ((ball 0 (2 * R)).indicator f) where
  meas := H.meas.indicator measurableSet_ball
  bdd := by
    obtain ⟨M, hM⟩ := H.bdd
    refine ⟨|M|, fun z ↦ ?_⟩
    by_cases hz : z ∈ ball (0 : ℂ) (2 * R)
    · rw [indicator_of_mem hz]; exact (hM z hz).trans (le_abs_self M)
    · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg M
  supp z hz := indicator_of_notMem hz f

/-- `Ψ + G ⋆ f` is weakly harmonic. -/
theorem Problem.weaklyHarmonicOn (H : Problem R Ψ f) :
    TauCeti.WeaklyHarmonicOn volume (disc (2 * R))
      (fun z ↦ Ψ z + newton ((ball 0 (2 * R)).indicator f) z) := by
  have hu : LocallyIntegrableOn (newton ((ball 0 (2 * R)).indicator f)) (disc (2 * R)) volume :=
    (H.source.hasWeakFDerivOn (disc (2 * R))).locallyIntegrableOn
  have hΨ : LocallyIntegrableOn Ψ (disc (2 * R)) volume := H.int.locallyIntegrableOn
  refine TauCeti.weaklyHarmonicOn_iff.2 ⟨hΨ.add hu, fun φ ↦ ?_⟩
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (φ : ℂ → ℝ) := φ.contDiff
  have h2 : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have h3 : ContDiff ℝ 2 (φ : ℂ → ℝ) := h1.of_le two_le_smooth
  have h4 : tsupport (φ : ℂ → ℝ) ⊆ ball 0 (2 * R) := φ.tsupport_subset
  have i1 := integrable_mul_laplacian H.cont h3 h2 h4
  have i2 := φ.integrable_laplacian_smul le_top hu
  have e1 := H.eq φ h1 h2 h4
  have e2 := H.source.integral_laplacian h3 h2
  have e3 : ∫ z, f z * φ z = ∫ z, φ z * (ball 0 (2 * R)).indicator f z := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) (2 * R)
    · simp only [indicator_of_mem hz]; ring
    · have : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (h4 h)
      simp only [this, mul_zero, zero_mul]
  have e4 : ∀ z, (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) z •
      (Ψ z + newton ((ball 0 (2 * R)).indicator f) z) =
      Ψ z * (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) z +
        (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) z •
          newton ((ball 0 (2 * R)).indicator f) z := fun z ↦ by
    simp only [smul_eq_mul]; ring
  simp_rw [e4]
  rw [integral_add i1 i2, e1, e3]
  simp only [smul_eq_mul]
  rw [e2, add_neg_cancel]

end AKMW.Limit

end
