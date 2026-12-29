module

public import AKMW.Lib.Dbar.TransferLap
public import AKMW.Lib.Dbar.Hormander
public import AKMW.Lib.Dbar.PsiLap

/-!
# The curvature of `Φ = Ψ_N + b_{N,R}` (1504-1518)

If `Δ₀Ψ ≥ 2 · 1_E` in distributions and `E` has Lebesgue measure at least `ℓ R / 2`, `ℓ R ≥ 4 π`,
then the negative mass `4 π ρ ≤ (8 π / (ℓ R)) 1_E` of `Δ₀ b` is absorbed: `Δ₀(Ψ + b) ≥ 0` on `ℂ`,
and `Δ₀(Ψ + b) ≥ 4 / (17² R²)` on `B_{3R}` if `E ⊆ B_R`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

variable {R α β : ℝ} {E U V : Set ℂ} {Φ Ψ g g' φ : ℂ → ℝ}

theorem LocBdd.add {Ψ₁ Ψ₂ : ℂ → ℝ} (h₁ : LocBdd Ψ₁) (h₂ : LocBdd Ψ₂) :
    LocBdd fun z ↦ Ψ₁ z + Ψ₂ z :=
  ⟨h₁.meas.add h₂.meas, fun K hK ↦ by
    obtain ⟨C₁, hC₁⟩ := h₁.bdd K hK
    obtain ⟨C₂, hC₂⟩ := h₂.bdd K hK
    exact ⟨C₁ + C₂, fun z hz ↦ (abs_add_le _ _).trans (add_le_add (hC₁ z hz) (hC₂ z hz))⟩⟩

/-- The lower bound may be decreased and the open set shrunk. -/
theorem laplacianGE_mono (h : LaplacianGE Φ g U) (hVU : V ⊆ U)
    (hg : LocBdd g) (hg' : LocBdd g') (hle : ∀ z ∈ V, g' z ≤ g z) : LaplacianGE Φ g' V := by
  intro φ hφ hc hs h0
  refine le_trans ?_ (h φ hφ hc (hs.trans hVU) h0)
  have i : ∀ {k : ℂ → ℝ}, LocBdd k → Integrable (fun z ↦ k z * φ z) area := fun hk ↦ by
    have := (locallyIntegrable_area_iff.2
      hk.locallyIntegrable).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    simpa using this
  refine integral_mono (i hg') (i hg) fun z ↦ ?_
  by_cases hz : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (hle z (hs hz)) (h0 z)
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem locBdd_const (c : ℝ) : LocBdd fun _ ↦ c :=
  ⟨measurable_const, fun _ _ ↦ ⟨|c|, fun _ _ ↦ le_rfl⟩⟩

theorem locBdd_curv [IsProbabilityMeasure (unif E)] (hR : 0 < R) :
    LocBdd fun z ↦ ∫ w, curvKer R (z - w) ∂unif E := by
  have h : Measurable fun x : ℂ × ℂ ↦ curvKer R (x.1 - x.2) :=
    (continuous_curvKer hR).measurable.comp (measurable_fst.sub measurable_snd)
  refine ⟨h.stronglyMeasurable.integral_prod_right'.measurable, fun _ _ ↦
    ⟨4 / R ^ 2, fun z _ ↦ ?_⟩⟩
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ curvKer_nonneg _ _)]
  have h1 := integral_mono_of_nonneg (μ := unif E) (.of_forall fun w ↦ curvKer_nonneg R (z - w))
    (integrable_const (4 / R ^ 2)) (.of_forall fun w ↦ curvKer_le hR (z - w))
  simpa using h1

theorem integral_unif (E : Set ℂ) (f : ℂ → ℝ) :
    ∫ w, f w ∂unif E = (volume.real E)⁻¹ * ∫ w in E, f w := by
  rw [unif, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

theorem IsPlate.real_le (H : IsPlate R α β E) : (β - α) * R / 2 ≤ volume.real E := by
  have h := ENNReal.toReal_mono H.fin H.le
  rwa [ENNReal.toReal_ofReal (by
    have h1 := H.R_pos; have h2 := sub_pos.2 H.lt; positivity)] at h

/-- `4 π ρ_{N,R} ≤ 8 π / (ℓ R) ≤ 2` on `E` (1510-1511). -/
theorem IsPlate.density_le (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R) :
    4 * Real.pi * (volume.real E)⁻¹ ≤ 8 * Real.pi / ((β - α) * R) ∧
      8 * Real.pi / ((β - α) * R) ≤ 2 := by
  have h1 := H.R_pos
  have h2 := sub_pos.2 H.lt
  have h3 : 0 < (β - α) * R := by positivity
  have h4 := H.real_le
  have h5 : 0 < volume.real E := by linarith
  have hpi := Real.pi_pos
  constructor
  · rw [← div_eq_mul_inv, div_le_div_iff₀ h5 h3]
    nlinarith
  · rw [div_le_iff₀ h3]; linarith

/-- `Δ₀(Ψ + b) ≥ 4 R² ∫ (R² + |z - w|²)⁻² dν(w)` on `ℂ` (1504-1513). -/
theorem IsPlate.laplacianGE_add (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R)
    (hΨ : LocBdd Ψ) (hE : LaplacianGE Ψ (E.indicator fun _ ↦ 2) univ) :
    LaplacianGE (fun z ↦ Ψ z + transfer R (unif E) z)
      (fun z ↦ ∫ w, curvKer R (z - w) ∂unif E) univ := by
  intro φ hφ hc _ h0
  have := H.prob
  have hpi := Real.pi_pos
  have i1 := hΨ.integrable_mul_laplacian hφ hc
  have i2 := H.locBdd.integrable_mul_laplacian hφ hc
  have h1 := hE φ hφ hc (subset_univ _) h0
  have h2 := integral_transfer_mul_laplacian (R := R) H.R_pos H.integrable H.transfer_le hφ hc
  have h3 : ∫ z, E.indicator (fun _ ↦ (2 : ℝ)) z * φ z ∂area =
      Real.pi⁻¹ * (2 * ∫ z in E, φ z) := by
    rw [integral_area_real, ← integral_indicator H.meas,
      ← integral_const_mul (2 : ℝ) (E.indicator φ)]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ E <;> simp [hz]
  rw [h3, integral_area_real] at h1
  rw [integral_unif] at h2
  rw [integral_area_real, integral_area_real]
  simp only [add_mul]
  rw [integral_add i1 i2, h2]
  have h4 : 0 ≤ ∫ z in E, φ z := integral_nonneg (f := φ) h0
  have h5 := (H.density_le hR).1.trans (H.density_le hR).2
  have h6 := le_of_mul_le_mul_left h1 (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h5 h4
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- `Δ₀Φ ≥ 0` on `ℂ` (1512-1513). -/
theorem IsPlate.laplacianGE_zero (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R)
    (hΨ : LocBdd Ψ) (hE : LaplacianGE Ψ (E.indicator fun _ ↦ 2) univ) :
    LaplacianGE (fun z ↦ Ψ z + transfer R (unif E) z) (fun _ ↦ 0) univ := by
  have := H.prob
  exact laplacianGE_mono (H.laplacianGE_add hR hΨ hE) subset_rfl (locBdd_curv H.R_pos)
    (locBdd_const 0) fun z _ ↦ integral_nonneg fun _ ↦ curvKer_nonneg _ _

/-- `Δ₀Φ ≥ 4 / (17² R²)` on `B_{3R}` (1517-1518). -/
theorem IsPlate.laplacianGE_ball (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R)
    (hΨ : LocBdd Ψ) (hE : LaplacianGE Ψ (E.indicator fun _ ↦ 2) univ) (hsub : E ⊆ ball 0 R) :
    LaplacianGE (fun z ↦ Ψ z + transfer R (unif E) z) (fun _ ↦ 4 / (17 ^ 2 * R ^ 2))
      (ball 0 (3 * R)) := by
  have := H.prob
  have hR0 := H.R_pos
  refine laplacianGE_mono (H.laplacianGE_add hR hΨ hE) (subset_univ _) (locBdd_curv hR0)
    (locBdd_const _) fun z hz ↦ ?_
  have hae : ∀ᵐ w ∂unif E, 4 / (17 ^ 2 * R ^ 2) ≤ curvKer R (z - w) := by
    refine Measure.ae_smul_measure ((ae_restrict_iff' H.meas).2 (.of_forall fun w hw ↦ ?_)) _
    have h1 : ‖z - w‖ ≤ 4 * R := by
      have h2 := mem_ball_zero_iff.1 hz
      have h3 := mem_ball_zero_iff.1 (hsub hw)
      linarith [norm_sub_le z w]
    have h2 : ‖z - w‖ ^ 2 ≤ (4 * R) ^ 2 := by gcongr
    have h3 : (‖z - w‖ ^ 2 + R ^ 2) ^ 2 ≤ (17 * R ^ 2) ^ 2 := by
      gcongr; linarith
    rw [curvKer, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * (‖z - w‖ ^ 2 + R ^ 2) ^ 2 ≤ 4 * (17 * R ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hi : Integrable (fun w ↦ curvKer R (z - w)) (unif E) :=
    Integrable.of_bound ((continuous_curvKer hR0).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (4 / R ^ 2)
      (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (curvKer_nonneg _ _)]; exact curvKer_le hR0 _)
  have h := integral_mono_ae (integrable_const (μ := unif E) (4 / (17 ^ 2 * R ^ 2))) hi hae
  simpa using h

end AKMW.Dbar

end
