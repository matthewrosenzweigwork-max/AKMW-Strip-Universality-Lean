module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import AKMW.Defs.Dbar
public import AKMW.Defs.Dz

/-!
# Calculus of `∂` and `∂̄`

Product rule, conjugation, `∂∂̄ = ∂̄∂ = Δ₀ / 4`, and integration by parts against functions of
compact support, for the operators `dz` and `dbar`.
-/

open MeasureTheory Filter Topology Set Complex InnerProductSpace
open scoped ComplexConjugate

public section

namespace AKMW.Dbar

variable {f g : ℂ → ℂ} {z : ℂ}

theorem dbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z := by
  have h : HasFDerivAt (fun w ↦ f w * g w) _ z := hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [dbar, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring

theorem dz_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z := by
  have h : HasFDerivAt (fun w ↦ f w * g w) _ z := hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [dz, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  have h : HasFDerivAt (fun w ↦ f w + g w) _ z := hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [dbar, h.fderiv, add_apply]
  ring

theorem dbar_const_mul (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ c * f w) z = c * dbar f z := by
  have h : HasFDerivAt (fun w ↦ c * f w) _ z := hf.hasFDerivAt.const_mul c
  simp only [dbar, h.fderiv, smul_apply, smul_eq_mul]
  ring

theorem dz_conj (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ conj (f w)) z = conj (dbar f z) := by
  have h : HasFDerivAt (fun w ↦ conj (f w)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt
  simp only [dz, dbar, h.fderiv, ContinuousLinearMap.comp_apply, map_div₀, map_add, map_mul, conj_I,
    map_ofNat]
  simp
  ring

theorem dbar_conj (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ conj (f w)) z = conj (dz f z) := by
  have h : HasFDerivAt (fun w ↦ conj (f w)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt
  simp only [dz, dbar, h.fderiv, ContinuousLinearMap.comp_apply, map_div₀, map_sub, map_mul, conj_I,
    map_ofNat]
  simp

/-- `∂(e^Φ) = e^Φ ∂Φ`. -/
theorem dz_exp {P : ℂ → ℝ} (hP : DifferentiableAt ℝ P z) :
    dz (fun w ↦ (Real.exp (P w) : ℂ)) z = Real.exp (P z) * dz (fun w ↦ (P w : ℂ)) z := by
  have h1 : HasFDerivAt (fun w ↦ (P w : ℂ)) (ofRealCLM.comp (fderiv ℝ P z)) z :=
    ofRealCLM.hasFDerivAt.comp z hP.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ (Real.exp (P w) : ℂ))
      (ofRealCLM.comp (Real.exp (P z) • fderiv ℝ P z)) z :=
    ofRealCLM.hasFDerivAt.comp z hP.hasFDerivAt.exp
  simp only [dz, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_apply,
    smul_eq_mul, ofReal_mul]
  ring

theorem dbar_exp {P : ℂ → ℝ} (hP : DifferentiableAt ℝ P z) :
    dbar (fun w ↦ (Real.exp (P w) : ℂ)) z = Real.exp (P z) * dbar (fun w ↦ (P w : ℂ)) z := by
  have h1 : HasFDerivAt (fun w ↦ (P w : ℂ)) (ofRealCLM.comp (fderiv ℝ P z)) z :=
    ofRealCLM.hasFDerivAt.comp z hP.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ (Real.exp (P w) : ℂ))
      (ofRealCLM.comp (Real.exp (P z) • fderiv ℝ P z)) z :=
    ofRealCLM.hasFDerivAt.comp z hP.hasFDerivAt.exp
  simp only [dbar, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_apply,
    smul_eq_mul, ofReal_mul]
  ring

theorem conj_dz_ofReal (P : ℂ → ℝ) (z : ℂ) (hP : DifferentiableAt ℝ P z) :
    conj (dz (fun w ↦ (P w : ℂ)) z) = dbar (fun w ↦ (P w : ℂ)) z := by
  have h : DifferentiableAt ℝ (fun w ↦ (P w : ℂ)) z := ofRealCLM.differentiableAt.comp z hP
  rw [← dbar_conj h]
  simp

theorem contDiff_dbar {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (dbar f) := by
  have h := hf.fderiv_right hmn
  unfold dbar
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

theorem contDiff_dz {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (dz f) := by
  have h := hf.fderiv_right hmn
  unfold dz
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

theorem dbar_eq_zero_of_notMem (hz : z ∉ tsupport f) : dbar f z = 0 := by
  have : fderiv ℝ f z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  simp [dbar, this]

theorem dz_eq_zero_of_notMem (hz : z ∉ tsupport f) : dz f z = 0 := by
  have : fderiv ℝ f z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  simp [dz, this]

theorem hasCompactSupport_dbar (hf : HasCompactSupport f) : HasCompactSupport (dbar f) :=
  hf.mono' fun z hz ↦ by
    by_contra h
    exact hz (dbar_eq_zero_of_notMem h)

theorem hasCompactSupport_dz (hf : HasCompactSupport f) : HasCompactSupport (dz f) :=
  hf.mono' fun z hz ↦ by
    by_contra h
    exact hz (dz_eq_zero_of_notMem h)

private theorem hasFDerivAt_partial (hf : ContDiff ℝ 2 f) (v z : ℂ) :
    HasFDerivAt (fun w ↦ fderiv ℝ f w v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
  (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt

/-- `∂̄∂ = Δ₀ / 4`. -/
theorem dbar_dz (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dbar (dz f) z = (Laplacian.laplacian f : ℂ → ℂ) z / 4 := by
  have h : HasFDerivAt (dz f) _ z :=
    (((hasFDerivAt_partial hf 1 z).sub ((hasFDerivAt_partial hf I z).const_mul I)).mul_const
      (2 : ℂ)⁻¹)
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := z) (by simp) I 1
  rw [dbar, h.fderiv, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  linear_combination (-(4 : ℂ)⁻¹ * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

/-- `∂∂̄ = Δ₀ / 4`. -/
theorem dz_dbar (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dz (dbar f) z = (Laplacian.laplacian f : ℂ → ℂ) z / 4 := by
  have h : HasFDerivAt (dbar f) _ z :=
    (((hasFDerivAt_partial hf 1 z).add ((hasFDerivAt_partial hf I z).const_mul I)).mul_const
      (2 : ℂ)⁻¹)
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := z) (by simp) I 1
  rw [dz, h.fderiv, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs]
  linear_combination (-(4 : ℂ)⁻¹ * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

private theorem integral_mul_partial (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f) (v : ℂ) :
    Integrable (fun z ↦ f z * fderiv ℝ g z v) ∧ Integrable (fun z ↦ fderiv ℝ f z v * g z) ∧
      ∫ z, f z * fderiv ℝ g z v = -∫ z, fderiv ℝ f z v * g z := by
  have cf : Continuous fun z ↦ fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cg : Continuous fun z ↦ fderiv ℝ g z v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Integrable fun z ↦ f z * fderiv ℝ g z v :=
    (hf.continuous.mul cg).integrable_of_hasCompactSupport hc.mul_right
  have h2 : Integrable fun z ↦ fderiv ℝ f z v * g z :=
    (cf.mul hg.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_right
  refine ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ ↦ hf.differentiable one_ne_zero x) fun x _ ↦ hg.differentiable one_ne_zero x⟩

/-- `∫ f ∂̄g = -∫ ∂̄f g` when `f` has compact support. -/
theorem integral_mul_dbar (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport f) :
    ∫ z, f z * dbar g z = -∫ z, dbar f z * g z := by
  obtain ⟨a1, a2, a3⟩ := integral_mul_partial hf hg hc 1
  obtain ⟨b1, b2, b3⟩ := integral_mul_partial hf hg hc I
  have e1 : ∀ z, f z * dbar g z = (f z * fderiv ℝ g z 1 + I * (f z * fderiv ℝ g z I)) * 2⁻¹ :=
    fun z ↦ by rw [dbar]; ring
  have e2 : ∀ z, dbar f z * g z = (fderiv ℝ f z 1 * g z + I * (fderiv ℝ f z I * g z)) * 2⁻¹ :=
    fun z ↦ by rw [dbar]; ring
  simp_rw [e1, e2]
  rw [integral_mul_const, integral_mul_const, integral_add a1 (b1.const_mul I),
    integral_add a2 (b2.const_mul I), integral_const_mul, integral_const_mul, a3, b3]
  ring

/-- `∫ f ∂g = -∫ ∂f g` when `f` has compact support. -/
theorem integral_mul_dz (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport f) :
    ∫ z, f z * dz g z = -∫ z, dz f z * g z := by
  obtain ⟨a1, a2, a3⟩ := integral_mul_partial hf hg hc 1
  obtain ⟨b1, b2, b3⟩ := integral_mul_partial hf hg hc I
  have e1 : ∀ z, f z * dz g z = (f z * fderiv ℝ g z 1 - I * (f z * fderiv ℝ g z I)) * 2⁻¹ :=
    fun z ↦ by rw [dz]; ring
  have e2 : ∀ z, dz f z * g z = (fderiv ℝ f z 1 * g z - I * (fderiv ℝ f z I * g z)) * 2⁻¹ :=
    fun z ↦ by rw [dz]; ring
  simp_rw [e1, e2]
  rw [integral_mul_const, integral_mul_const, integral_sub a1 (b1.const_mul I),
    integral_sub a2 (b2.const_mul I), integral_const_mul, integral_const_mul, a3, b3]
  ring

end AKMW.Dbar

end
