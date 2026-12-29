module

public import AKMW.Lib.Dbar.Mollify
public import AKMW.Lib.Limit.WeakLap
public import AKMW.Lib.Potential.Weights
public import AKMW.Lib.Potential.Laplace

/-!
# `Ψ_N` on the whole plane (985-987, 1534)

`Ψ_N` is measurable and locally bounded, `Δ₀Ψ_N = 2 μ_N` in distributions on `ℂ`, where `μ_N` is
the image of `2 N σ` in the microscopic coordinate, and `Q̂(Z) ≤ C + 2 log |Z|` at infinity.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {s θ : ℝ} {N : ℕ} {a : ℂ} {φ : ℂ → ℝ}

theorem locBdd_hatQ (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    LocBdd fun z ↦ (hatQ Q σ z).toReal := by
  obtain ⟨P, hP, hPQ, -⟩ := Potential.exists_isMinimizer hset
  have := hP.prob
  have he : (fun z ↦ (hatQ Q σ z).toReal) = Potential.realHat P σ := funext fun z ↦ by
    rw [← hPQ, hP.toReal_hatQ]
  rw [he]
  refine ⟨Potential.measurable_realHat, fun K hK ↦ ?_⟩
  obtain ⟨m, hm⟩ := hP.exists_le_realHat
  obtain ⟨C, hC⟩ := hP.exists_realHat_le
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine ⟨|m| + |C + 2 * M|, fun z hz ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [hm z, neg_abs_le m, abs_nonneg (C + 2 * M)]
  · linarith [hC z, hM z hz, le_abs_self (C + 2 * M), abs_nonneg m]

theorem locBdd_PsiN (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) (a : ℂ) (s θ : ℝ) :
    LocBdd (PsiN Q σ N a s θ) := by
  have h := locBdd_hatQ hset
  have hH : Continuous fun z ↦ 2 * (HN Q N a s θ z).re :=
    continuous_const.mul (continuous_re.comp differentiable_HN.continuous)
  refine ⟨((h.meas.comp (continuous_chart a s θ).measurable).const_mul _).sub hH.measurable,
    fun K hK ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.bdd _ (hK.image (continuous_chart a s θ))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨N * C + M, fun z hz ↦ ?_⟩
  have h1 := hC _ (mem_image_of_mem _ hz)
  have h2 := hM z hz
  rw [Real.norm_eq_abs] at h2
  calc |PsiN Q σ N a s θ z| ≤ |N * (hatQ Q σ (chart a s θ z)).toReal| +
        |2 * (HN Q N a s θ z).re| := abs_sub _ _
    _ ≤ N * C + M := by
        rw [abs_mul, Nat.abs_cast]
        gcongr

/-- `Q̂(Z) ≤ C + 2 log |Z|` for large `Z` (1534). -/
theorem exists_hatQ_le_log (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    ∃ r C : ℝ, 1 ≤ r ∧ ∀ Z, r ≤ ‖Z‖ → (hatQ Q σ Z).toReal ≤ C + 2 * Real.log ‖Z‖ := by
  obtain ⟨P, hP, hPQ, -⟩ := Potential.exists_isMinimizer hset
  obtain ⟨R, hR, h⟩ := hP.exists_abs_realHat_sub_le
  refine ⟨max 1 (2 * R), Potential.potConst P σ + 2, le_max_left _ _, fun Z hZ ↦ ?_⟩
  have h1 : 2 * R ≤ ‖Z‖ := (le_max_right _ _).trans hZ
  have h0 : 0 < ‖Z‖ := by linarith
  have h2 := (abs_le.1 (h Z h1)).2
  have h3 : 4 * R / ‖Z‖ ≤ 2 := by rw [div_le_iff₀ h0]; linarith
  rw [← hPQ, hP.toReal_hatQ]
  linarith

theorem LocBdd.integrable_mul_laplacian {Φ : ℂ → ℝ} (h : LocBdd Φ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable fun z ↦ Φ z * (Laplacian.laplacian φ : ℂ → ℝ) z := by
  have := h.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
    (Potential.continuous_laplacian hφ) (Potential.hasCompactSupport_laplacian hc)
  simpa using this

/-- `∫ Ψ_N Δφ dA = 2 ∫ φ dμ_N` for all test functions, `μ_N` the image of `2 N σ`. -/
theorem integral_PsiN_laplacian_resc (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hs : 0 < s) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, PsiN Q σ N a s θ z * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
      2 * ∫ z, φ z ∂resc σ N a s θ := by
  obtain ⟨P, hP, hPQ, -⟩ := Potential.exists_isMinimizer hset
  set e := chartHomeo a hs.ne' θ with he
  set ψ : ℂ → ℝ := φ ∘ e.symm with hψ
  have hψφ : ∀ z, ψ (chart a s θ z) = φ z := fun z ↦ congrArg φ (e.symm_apply_apply z)
  have hψd : ContDiff ℝ ∞ ψ := by
    refine hφ.comp ?_
    change ContDiff ℝ ∞ fun Z ↦ ((s : ℂ) * exp (θ * I))⁻¹ * (Z - a)
    fun_prop
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph e.symm
  have hL := hP.integral_hatQ_mul_laplacian hψd hψc
  simp only [hPQ] at hL
  rw [Limit.integral_area] at hL
  have hΔ : ∀ z, (Laplacian.laplacian φ : ℂ → ℝ) z =
      s ^ 2 * (Laplacian.laplacian ψ : ℂ → ℝ) (chart a s θ z) := fun z ↦ by
    rw [← laplacian_comp_chart, funext hψφ]
  have hb := locBdd_hatQ hset
  have hb' : LocBdd fun z ↦ (hatQ Q σ (chart a s θ z)).toReal :=
    ⟨hb.meas.comp (continuous_chart a s θ).measurable, fun K hK ↦ by
      obtain ⟨C, hC⟩ := hb.bdd _ (hK.image (continuous_chart a s θ))
      exact ⟨C, fun z hz ↦ hC _ (mem_image_of_mem _ hz)⟩⟩
  have i1 := hb'.integrable_mul_laplacian hφ hc
  have hH : Continuous fun z ↦ 2 * (HN Q N a s θ z).re :=
    continuous_const.mul (continuous_re.comp differentiable_HN.continuous)
  have hHb : LocBdd fun z ↦ 2 * (HN Q N a s θ z).re :=
    ⟨hH.measurable, fun _ hK ↦ by
      simpa only [← Real.norm_eq_abs] using hK.exists_bound_of_continuousOn hH.continuousOn⟩
  have i2 := hHb.integrable_mul_laplacian hφ hc
  have e1 : ∫ z, (hatQ Q σ (chart a s θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ Z, (hatQ Q σ Z).toReal * (Laplacian.laplacian ψ : ℂ → ℝ) Z := by
    rw [← integral_chart (a := a) (θ := θ) hs.ne'
      (fun Z ↦ (hatQ Q σ Z).toReal * (Laplacian.laplacian ψ : ℂ → ℝ) Z), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [hΔ]; ring)
  have e3 : ∀ z, PsiN Q σ N a s θ z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      N * ((hatQ Q σ (chart a s θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z) -
        2 * (HN Q N a s θ z).re * (Laplacian.laplacian φ : ℂ → ℝ) z := fun z ↦ by
    rw [PsiN]; ring
  have e4 : ∫ z, φ z ∂resc σ N a s θ = 2 * N * ∫ Z, ψ Z ∂σ := by
    rw [resc, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_map measurable_chartInv.aemeasurable hφ.continuous.aestronglyMeasurable]
    rfl
  rw [Limit.integral_area]
  simp_rw [e3]
  rw [integral_sub (i1.const_mul _) i2, integral_const_mul,
    integral_harmonic_laplacian harmonicOnNhd_two_re_HN hφ hc, sub_zero, e1, e4]
  linear_combination (N : ℝ) * hL

/-- `Ψ_N` is subharmonic in the sense of distributions. -/
theorem laplacianGE_PsiN (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hs : 0 < s) :
    LaplacianGE (PsiN Q σ N a s θ) (fun _ ↦ 0) univ := fun φ hφ hc _ h0 ↦ by
  rw [integral_PsiN_laplacian_resc hset hs hφ hc]
  simp only [zero_mul, integral_zero]
  exact mul_nonneg two_pos.le (integral_nonneg h0)

end AKMW.Dbar

end
