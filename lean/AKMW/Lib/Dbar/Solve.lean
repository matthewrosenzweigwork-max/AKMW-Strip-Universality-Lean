module

public import AKMW.Lib.Dbar.Entire
public import AKMW.Lib.Dbar.Plate

/-!
# The solution `u_{N,R}` (1518-1528)

For an entire `f` and a cutoff `χ_R`, there is a solution of `∂̄u = f ∂̄χ_R` with
`∫ |u|² e^{-Ψ} ≤ C ∫_{A_R} |f|² e^{-Ψ}`, `A_R = {R ≤ |z| ≤ 2R}`; `χ_R f - u` has an entire
representative.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

variable {R α β K : ℝ} {E : Set ℂ} {Ψ χ : ℂ → ℝ} {f : ℂ → ℂ}

/-- The properties of the cutoff `χ_R` of (1434-1435). -/
structure IsCutoff (χ : ℂ → ℝ) (R K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  one : ∀ z ∈ ball (0 : ℂ) R, χ z = 1
  supp : tsupport χ ⊆ ball 0 (2 * R)
  range : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1
  deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ K / R

theorem IsCutoff.compact (H : IsCutoff χ R K) : HasCompactSupport χ :=
  (isCompact_closedBall (0 : ℂ) (2 * R)).of_isClosed_subset (isClosed_tsupport χ)
    (H.supp.trans ball_subset_closedBall)

/-- `|∂̄χ_R| ≤ C / R` and `supp ∂̄χ_R ⊂ A_R` (1435, 1518). -/
theorem IsCutoff.enorm_dbar_le (H : IsCutoff χ R K) (z : ℂ) :
    ‖dbar (fun w ↦ (χ w : ℂ)) z‖ₑ ≤
      {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}.indicator (fun _ ↦ ENNReal.ofReal (K / R)) z := by
  have h1 : HasFDerivAt (fun w ↦ (χ w : ℂ)) (ofRealCLM.comp (fderiv ℝ χ z)) z :=
    ofRealCLM.hasFDerivAt.comp z (H.smooth.differentiable (by simp) z).hasFDerivAt
  have e : dbar (fun w ↦ (χ w : ℂ)) z = ((fderiv ℝ χ z 1 : ℝ) + I * (fderiv ℝ χ z I : ℝ)) / 2 := by
    simp only [dbar, h1.fderiv, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  by_cases hz : z ∈ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}
  · rw [indicator_of_mem hz, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := (fderiv ℝ χ z).le_opNorm 1
    have h3 := (fderiv ℝ χ z).le_opNorm I
    rw [norm_one, mul_one] at h2
    rw [norm_I, mul_one] at h3
    rw [e, norm_div]
    have h4 := norm_add_le ((fderiv ℝ χ z 1 : ℝ) : ℂ) (I * (fderiv ℝ χ z I : ℝ))
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real] at h4
    have h5 := H.deriv z
    have h6 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h6, div_le_iff₀ two_pos]
    linarith
  · rw [indicator_of_notMem hz]
    have h2 : fderiv ℝ χ z = 0 := by
      rw [mem_setOf_eq, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · have h3 : χ =ᶠ[𝓝 z] fun _ ↦ 1 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) H.one
        rw [h3.fderiv_eq]; simp
      · have h3 : z ∉ tsupport χ := fun h ↦ by
          have := mem_ball_zero_iff.1 (H.supp h); linarith
        exact image_eq_zero_of_notMem_tsupport fun h ↦ h3 (tsupport_fderiv_subset ℝ h)
    rw [e, h2]; simp

theorem measurable_exp_neg (h : LocBdd Ψ) :
    Measurable fun z ↦ ENNReal.ofReal (Real.exp (-Ψ z)) := by
  have := h.meas; fun_prop

/-- The solution of `∂̄u = f ∂̄χ_R` and its estimate (1518-1526). -/
theorem IsPlate.exists_solution (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R)
    (hΨ : LocBdd Ψ) (hE : LaplacianGE Ψ (E.indicator fun _ ↦ 2) univ) (hsub : E ⊆ ball 0 R)
    (hχ : IsCutoff χ R K) (hf : Differentiable ℂ f) :
    ∃ u, DbarEq u (fun z ↦ f z * dbar (fun w ↦ (χ w : ℂ)) z) ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area ≤
        ENNReal.ofReal (17 ^ 2 * K ^ 2 * Real.exp (2 * transferConst)) *
          ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖f z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-Ψ z)) ∂area := by
  have hR0 := H.R_pos
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hχ.deriv 0)
    by_contra hcon
    exact absurd h (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hcon) hR0))
  set A : Set ℂ := {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R} with hA
  have hAm : MeasurableSet A := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  set Φ : ℂ → ℝ := fun z ↦ Ψ z + transfer R (unif E) z with hΦ
  have hΦb : LocBdd Φ := hΨ.add H.locBdd
  set h : ℂ → ℂ := fun z ↦ f z * dbar (fun w ↦ (χ w : ℂ)) z with hh
  have hχ' : ContDiff ℝ ∞ fun z ↦ (χ z : ℂ) := contDiff_ofReal hχ.smooth
  have hχc' : HasCompactSupport fun z ↦ (χ z : ℂ) :=
    hχ.compact.comp_left (g := fun x : ℝ ↦ (x : ℂ)) ofReal_zero
  have hhs : ContDiff ℝ ∞ h :=
    ((hf.contDiff (n := ∞)).restrict_scalars ℝ).mul (contDiff_dbar hχ' (by simp))
  have hhc : HasCompactSupport h := (hasCompactSupport_dbar hχc').mul_left
  have hhA : ∀ z, h z ≠ 0 → z ∈ A := fun z hz ↦ by
    by_contra hcon
    have h1 := hχ.enorm_dbar_le z
    rw [indicator_of_notMem hcon] at h1
    exact hz (by simp [hh, enorm_eq_zero.1 (le_antisymm h1 zero_le)])
  have hAc : IsClosed A := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hhs' : tsupport h ⊆ ball 0 (3 * R) := by
    refine (closure_minimal (fun z hz ↦ hhA z hz) hAc).trans fun z hz ↦ ?_
    rw [mem_ball_zero_iff]; linarith [hz.2]
  obtain ⟨u, hu, hue⟩ := exists_dbarEq_of_laplacianGE hΦb (H.laplacianGE_zero hR hΨ hE)
    (by positivity) hhs hhc isOpen_ball hhs' (H.laplacianGE_ball hR hΨ hE hsub)
  refine ⟨u, hu, ?_⟩
  set B := 2 * transferConst with hB
  have h1 : ∀ z, ENNReal.ofReal (Real.exp (-Ψ z)) ≤
      ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (-Φ z)) := fun z ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [hΦ]
    linarith [H.transfer_le z]
  have h2 : ∀ z, ENNReal.ofReal (Real.exp (-Φ z)) ≤ ENNReal.ofReal (Real.exp (-Ψ z)) := fun z ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [hΦ]
    linarith [transfer_nonneg R (unif E) z]
  have h3 : ∀ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ≤ A.indicator (fun z ↦
      ENNReal.ofReal ((K / R) ^ 2) * (‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)))) z := fun z ↦ by
    by_cases hz : z ∈ A
    · have h4 := hχ.enorm_dbar_le z
      rw [indicator_of_mem hz] at h4 ⊢
      calc _ ≤ (‖f z‖ₑ * ENNReal.ofReal (K / R)) ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) := by
            refine mul_le_mul' ?_ (h2 z)
            rw [hh, enorm_mul]; gcongr
        _ = _ := by rw [mul_pow, ENNReal.ofReal_pow (by positivity)]; ring
    · have h4 : h z = 0 := by by_contra hcon; exact hz (hhA z hcon)
      simp [h4]
  have hexp := measurable_exp_neg hΨ
  calc ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp B) *
          (‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z))) ∂area := by
        refine lintegral_mono fun z ↦ ?_
        rw [mul_left_comm]; gcongr; exact h1 z
    _ = ENNReal.ofReal (Real.exp B) *
          ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp B) * (ENNReal.ofReal (4 / (4 / (17 ^ 2 * R ^ 2))) *
          ∫⁻ z, A.indicator (fun z ↦ ENNReal.ofReal ((K / R) ^ 2) *
            (‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)))) z ∂area) := by
        gcongr
        exact hue.trans (by gcongr with z; exact h3 z)
    _ = _ := by
        rw [lintegral_indicator hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

end AKMW.Dbar

end
