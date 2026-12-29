module

public import AKMW.Lib.Dbar.Hormander
public import TauCeti.Analysis.Complex.Wirtinger.Weyl
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Entire representatives (1527-1528)

If `∂̄u = f ∂̄χ` in distributions, with `f` entire and `χ` a cutoff, then `χ f - u` satisfies
`∂̄(χ f - u) = 0` and coincides almost everywhere with an entire function.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions

public section

namespace AKMW.Dbar

variable {u v f : ℂ → ℂ} {χ : ℂ → ℝ}

/-- Weyl's lemma for `∂̄`. -/
theorem exists_entire_of_dbarEq (h : DbarEq v fun _ ↦ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ v =ᵐ[volume] g := by
  have hv : LocallyIntegrable v volume := locallyIntegrable_area_iff.1 h.1
  have key : TauCeti.HasWeakConjWirtingerDerivOn volume (⊤ : Opens ℂ) v 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hv.locallyIntegrableOn _,
      (locallyIntegrable_zero).locallyIntegrableOn _, fun φ ↦ ?_⟩
    have hφ : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
    have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
    have hφ' : ContDiff ℝ ∞ fun z ↦ ((φ : ℂ → ℝ) z : ℂ) := contDiff_ofReal hφ
    have hφc' : HasCompactSupport fun z ↦ ((φ : ℂ → ℝ) z : ℂ) :=
      hφc.comp_left (g := fun x : ℝ ↦ (x : ℂ)) ofReal_zero
    have h1 := h.2 _ hφ' hφc'
    rw [integral_area_complex] at h1
    simp only [zero_mul, integral_zero, neg_eq_zero, mul_eq_zero] at h1
    have h2 : ∫ z, v z * dbar (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) z = 0 :=
      h1.resolve_left (by simp [Real.pi_ne_zero])
    have hd := hφ.differentiable (by simp)
    have hdc : ∀ w : ℂ, Continuous fun z ↦ fderiv ℝ (φ : ℂ → ℝ) z w := fun w ↦
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi : ∀ w : ℂ, Integrable fun z ↦ fderiv ℝ (φ : ℂ → ℝ) z w • v z := fun w ↦
      hv.integrable_smul_left_of_hasCompactSupport (hdc w) (hφc.fderiv_apply (𝕜 := ℝ) w)
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    simp only [fun z w ↦ (hd z).lineDeriv_eq_fderiv (v := w)]
    have hiI : Integrable fun z ↦ I • fderiv ℝ (φ : ℂ → ℝ) z I • v z := (hi I).smul I
    rw [← integral_smul, ← integral_add (hi 1) hiI]
    have e : ∀ z, fderiv ℝ (φ : ℂ → ℝ) z 1 • v z + I • fderiv ℝ (φ : ℂ → ℝ) z I • v z =
        2 * (v z * dbar (fun z ↦ ((φ : ℂ → ℝ) z : ℂ)) z) := fun z ↦ by
      have h1 : HasFDerivAt (fun w ↦ ((φ : ℂ → ℝ) w : ℂ))
          (ofRealCLM.comp (fderiv ℝ (φ : ℂ → ℝ) z)) z :=
        ofRealCLM.hasFDerivAt.comp z (hd z).hasFDerivAt
      simp only [dbar, h1.fderiv, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
        real_smul, smul_eq_mul]
      ring
    refine (integral_congr_ae (.of_forall e)).trans ?_
    rw [integral_const_mul, h2, mul_zero]
  obtain ⟨g, hg, hae⟩ := key.exists_differentiableOn_ae_eq
  refine ⟨g, ?_, ?_⟩
  · intro z
    exact (hg z (by simp)).differentiableAt (by simp)
  · simpa using hae

theorem dbar_of_differentiable (hf : Differentiable ℂ f) (z : ℂ) : dbar f z = 0 := by
  have h : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    ((hf z).hasFDerivAt.restrictScalars ℝ).fderiv
  have h2 : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    have := (fderiv ℂ f z).map_smul I 1
    simpa using this
  rw [dbar, h, ContinuousLinearMap.coe_restrictScalars', h2]
  linear_combination (fderiv ℂ f z 1 / 2) * I_sq

/-- (1527): `∂̄(χ f - u) = 0` in distributions. -/
theorem dbarEq_cutoff_sub (hf : Differentiable ℂ f) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hu : DbarEq u fun z ↦ f z * dbar (fun w ↦ (χ w : ℂ)) z) :
    DbarEq (fun z ↦ χ z * f z - u z) fun _ ↦ 0 := by
  have hfr : ContDiff ℝ ∞ f := (hf.contDiff (n := ∞)).restrict_scalars ℝ
  have hχ' : ContDiff ℝ ∞ fun z ↦ (χ z : ℂ) := contDiff_ofReal hχ
  have hχc' : HasCompactSupport fun z ↦ (χ z : ℂ) :=
    hχc.comp_left (g := fun x : ℝ ↦ (x : ℂ)) ofReal_zero
  have hp : ContDiff ℝ ∞ fun z ↦ (χ z : ℂ) * f z := hχ'.mul hfr
  have hpc : HasCompactSupport fun z ↦ (χ z : ℂ) * f z := hχc'.mul_right
  have hpl : LocallyIntegrable (fun z ↦ (χ z : ℂ) * f z) area :=
    locallyIntegrable_area_iff.2 hp.continuous.locallyIntegrable
  refine ⟨hpl.sub hu.1, fun φ hφ hφc ↦ ?_⟩
  have cd : Continuous (dbar φ) :=
    (contDiff_dbar (m := 1) (n := 2) (hφ.of_le (by simp)) (by norm_num)).continuous
  have i1 : Integrable (fun z ↦ (χ z : ℂ) * f z * dbar φ z) area :=
    hpl.integrable_smul_right_of_hasCompactSupport cd (hasCompactSupport_dbar hφc)
  have i2 : Integrable (fun z ↦ u z * dbar φ z) area :=
    hu.1.integrable_smul_right_of_hasCompactSupport cd (hasCompactSupport_dbar hφc)
  have h1 := hu.2 φ hφ hφc
  have h2 : ∫ z, (χ z : ℂ) * f z * dbar φ z ∂area =
      -∫ z, f z * dbar (fun w ↦ (χ w : ℂ)) z * φ z ∂area := by
    rw [integral_area_complex, integral_area_complex, integral_mul_dbar (hp.of_le (by simp))
      (hφ.of_le (by simp)) hpc, mul_neg]
    congr 2
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [dbar_mul (hχ'.differentiable (by simp) z) (hfr.differentiable (by simp) z),
      dbar_of_differentiable hf]
    ring
  simp only [sub_mul, zero_mul, integral_zero]
  rw [integral_sub i1 i2, h2, ← h1]
  ring

end AKMW.Dbar

end
