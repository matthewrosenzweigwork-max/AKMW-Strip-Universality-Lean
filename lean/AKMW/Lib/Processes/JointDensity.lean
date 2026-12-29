module

public import AKMW.Lib.Processes.KPointDet
public import AKMW.Lib.Processes.WeightedKernel

/-!
# The joint density of the rescaled points (paper 1618-1624)

With `q_j = s_N (p_j ∘ ζ_N) e^{-H_N}`, the rescaled points `(z_1, …, z_N)` have the density
`(1/N!) |det q_{j-1}(z_i)|² ∏ M_N(z_i) = (1/N!) det L^{(N)}(z_i, z_j) ∏ M_N(z_i)` with respect to
`dA^{⊗N}`.
-/

open MeasureTheory Filter Topology Set Polynomial TauCeti
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Processes

variable {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]} {s : ℝ}

/-- Source 1621-1624, the identity: `|det q_j(z_i)|² = det L^{(N)}(z_i, z_j)` for `N` points; in
particular the right side is real and nonnegative. -/
theorem norm_det_pull_sq (Q : ℂ → EReal) (P : Fin N → ℂ[X]) (a : ℂ) (s θ : ℝ) (z : Fin N → ℂ) :
    ((‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2 : ℝ) : ℂ) =
      (Matrix.of fun i j ↦ LN Q N a s θ P (z i) (z j)).det := by
  have h1 : (Matrix.of fun i j ↦ LN Q N a s θ P (z i) (z j)) =
      (Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)) *
        (Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).conjTranspose := by
    ext i j
    simp [Matrix.mul_apply, LN]
  rw [h1, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Source 1618-1624: the law of the rescaled points `z_i = e^{-iθ} (Z_i - a) / s` has the density
`(1/N!) |det q_{j-1}(z_i)|² ∏ M_N(z_i)` with respect to `dA^{⊗N}`. -/
theorem map_gibbs_eq_withDensity (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    (gibbs w N).map (fun x i ↦ Complex.exp (-(θ * Complex.I)) * (x i - a) / s) =
      (Measure.pi fun _ ↦ area).withDensity fun z ↦
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ *
          ‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2) *
        ∏ i, MN Q w N a s θ (z i) := by
  have hMfin (z : ℂ) : MN Q w N a s θ z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)
  have hMm : Measurable (MN Q w N a s θ) := by
    have h1 : Continuous (HN Q N a s θ) := by unfold HN; fun_prop
    have h2 : Measurable fun z ↦ w (chart a s θ z) :=
      hw.comp (Limit.continuous_chart a s θ).measurable
    exact (Complex.continuous_re.comp h1).measurable.const_mul 2 |>.exp.ennreal_ofReal.mul h2
  set g : (Fin N → ℂ) → Fin N → ℂ := fun x i ↦
    Complex.exp (-(θ * Complex.I)) * (x i - a) / s with hg
  have hgm : Measurable g := Measurable.of_eval fun j ↦ by
    have : Measurable fun x : Fin N → ℂ ↦ x j := measurable_pi_apply j
    exact ((this.sub_const a).const_mul _).div_const _
  have hgc (z : Fin N → ℂ) : g (fun i ↦ chart a s θ (z i)) = z := by
    funext i
    have h1 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have h2 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [hg, chart]
    rw [div_eq_iff h1]
    linear_combination (s : ℂ) * z i * h2
  -- the density in the two sets of variables
  have hdens (z : Fin N → ℂ) : ENNReal.ofReal (s ^ (2 * N)) *
      ((partition w N)⁻¹ * gibbsDensity w fun i ↦ chart a s θ (z i)) =
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ *
          ‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2) *
        ∏ i, MN Q w N a s θ (z i) := by
    have h1 : ∏ i, MN Q w N a s θ (z i) =
        ENNReal.ofReal (∏ i, (MN Q w N a s θ (z i)).toReal) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hMfin _)).symm
    have h2 : ‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2 =
        detK (LN Q N a s θ P) N z := by
      rw [detK, ← norm_det_pull_sq, Complex.ofReal_re]
    have h3 := detK_weightedKernel (m := fun z ↦ (MN Q w N a s θ z).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (LN Q N a s θ P) z
    have h4 : detK (weightedKernel (fun z ↦ (MN Q w N a s θ z).toReal) (LN Q N a s θ P)) N z =
        s ^ (2 * N) * (Matrix.of fun i j ↦ finiteRankKernel (orthoFun w P)
          (chart a s θ (z i)) (chart a s θ (z j))).det.re := by
      rw [detK]
      simp only [weightedKernel, frame_kernel_eq]
      rw [det_frame, Complex.re_ofReal_mul]
      rfl
    rw [(partition_and_density hw hfin hP).2.2,
      determinantalDensity_eq_re_det_finiteRankKernel_div_factorial, Fintype.card_fin, h1, h2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
        rw [← h2]; positivity)]
    congr 1
    rw [mul_assoc, mul_comm (detK (LN Q N a s θ P) N z), ← h3, h4]
    simp only [RCLike.re_eq_complex_re]
    ring
  have hdm : Measurable fun z : Fin N → ℂ ↦ ENNReal.ofReal ((N.factorial : ℝ)⁻¹ *
      ‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2) *
        ∏ i, MN Q w N a s θ (z i) := by
    refine Measurable.mul (Measurable.ennreal_ofReal ?_)
      (Finset.measurable_fun_prod _ fun i _ ↦ hMm.comp (measurable_pi_apply i))
    have h1 (j : Fin N) : Continuous (pull Q N a s θ (P j)) := by
      have h2 : Continuous fun z ↦ (P j).eval (chart a s θ z) :=
        (P j).continuous.comp (Limit.continuous_chart a s θ)
      unfold pull HN; fun_prop
    have h2 : Continuous fun z : Fin N → ℂ ↦
        (Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det :=
      Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
        (h1 j).comp (continuous_apply i))
    exact ((h2.norm.pow 2).const_mul _).measurable
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hFg : Measurable fun x ↦ F (g x) := hF.comp hgm
  rw [lintegral_map hF hgm, lintegral_withDensity_eq_lintegral_mul _ hdm hF, gibbs,
    lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gibbsDensity hw)
      hFg, smul_eq_mul,
    ← lintegral_const_mul _ ((measurable_gibbsDensity hw).mul hFg),
    ← lintegral_pi_chart a hs.ne' θ N, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  simp only [Pi.mul_apply]
  rw [hgc, ← hdens z]
  ring

/-- Source 1618-1624, second form: the density is `(1/N!) det L^{(N)}(z_i, z_j) ∏ M_N(z_i)`. -/
theorem map_gibbs_eq_withDensity_detK (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    (gibbs w N).map (fun x i ↦ Complex.exp (-(θ * Complex.I)) * (x i - a) / s) =
      (Measure.pi fun _ ↦ area).withDensity fun z ↦
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * detK (LN Q N a s θ P) N z) *
        ∏ i, MN Q w N a s θ (z i) := by
  rw [map_gibbs_eq_withDensity hw hfin hP Q a hs θ]
  congr 1
  funext z
  rw [detK, ← norm_det_pull_sq, Complex.ofReal_re]

end AKMW.Processes

end
