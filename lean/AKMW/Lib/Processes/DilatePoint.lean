module

public import AKMW.Lib.Processes.Expansion
public import AKMW.Lib.Limit.Chart
public import AKMW.Defs.ProcessLaw
public import AKMW.Defs.KPoint
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict

/-!
# Dilation of point configurations (paper 720-723)

`dilate κ ξ` multiplies the points of the configuration `ξ` by `κ`. Replacing the scale `s` by
`s / κ` multiplies the rescaled points by `κ` and replaces the `k`-point function `ρ_k` by
`κ^{-2k} ρ_k(· / κ)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

/-- Multiplication by `κ ≠ 0` as a homeomorphism of `ℂ`. -/
def dilHomeo {κ : ℝ} (hκ : κ ≠ 0) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (κ : ℂ) (Complex.ofReal_ne_zero.2 hκ)

theorem dilHomeo_apply {κ : ℝ} (hκ : κ ≠ 0) (z : ℂ) : dilHomeo hκ z = κ * z := rfl

/-- The configuration with the points of `ξ` multiplied by `κ ≠ 0`; by convention empty for
`κ = 0`. -/
def dilate (κ : ℝ) (ξ : PointMeasure ℂ) : PointMeasure ℂ :=
  if hκ : κ ≠ 0 then
    have := Measure.IsFiniteMeasureOnCompacts.map (ξ : Measure ℂ) (dilHomeo hκ)
    PointMeasure.mk ((ξ : Measure ℂ).map (dilHomeo hκ)) ξ.isIntegerValued.map
  else 0

variable {κ : ℝ}

theorem toMeasure_dilate (hκ : κ ≠ 0) (ξ : PointMeasure ℂ) :
    (dilate κ ξ : Measure ℂ) = (ξ : Measure ℂ).map fun z ↦ (κ : ℂ) * z := by
  have := Measure.IsFiniteMeasureOnCompacts.map (ξ : Measure ℂ) (dilHomeo hκ)
  rw [dilate, dite_eq_left hκ]
  exact PointMeasure.toMeasure_mk _ _

theorem measurable_dilate (κ : ℝ) : Measurable (dilate κ) := by
  by_cases hκ : κ ≠ 0
  · refine PointMeasure.measurable_iff.2 ?_
    simp only [toMeasure_dilate hκ]
    exact (Measure.measurable_map _ (measurable_const_mul _)).comp PointMeasure.measurable_toMeasure
  · have h1 : dilate κ = fun _ ↦ 0 := by
      funext ξ; rw [dilate, dite_eq_right hκ]
    rw [h1]
    exact measurable_const

/-- The points of a finite configuration are multiplied by `κ`. -/
theorem dilate_cfg (hκ : κ ≠ 0) {ι : Type*} (z : ι → ℂ) (R : Finset ι) :
    dilate κ (cfg z R) = cfg (fun i ↦ (κ : ℂ) * z i) R := by
  refine PointMeasure.ext ?_
  rw [toMeasure_dilate hκ, toMeasure_cfg, toMeasure_cfg]
  refine Measure.ext fun A hA ↦ ?_
  have hm : Measurable fun z : ℂ ↦ (κ : ℂ) * z := measurable_const_mul _
  rw [Measure.map_apply hm hA]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hm hA)]
  rfl

theorem ofTuple_eq_cfg {N : ℕ} (x : Fin N → ℂ) :
    PointMeasure.ofTuple x = cfg x Finset.univ := by
  rw [PointMeasure.ofTuple_def, cfg]

/-- Source 732-733: in `B`, the dilated configuration depends only on the points in a set `E` that
contains `κ⁻¹ B`. -/
theorem restrict_dilate_restrict (hκ : κ ≠ 0) {B E : Set ℂ} (hB : MeasurableSet B)
    (hBE : ∀ z : ℂ, (κ : ℂ) * z ∈ B → z ∈ E) (ξ : PointMeasure ℂ) :
    (dilate κ (ξ.restrict E)).restrict B = (dilate κ ξ).restrict B := by
  refine PointMeasure.ext (Measure.ext fun A hA ↦ ?_)
  have hm : Measurable fun z : ℂ ↦ (κ : ℂ) * z := measurable_const_mul _
  rw [PointMeasure.toMeasure_restrict, PointMeasure.toMeasure_restrict, toMeasure_dilate hκ,
    toMeasure_dilate hκ, PointMeasure.toMeasure_restrict, Measure.restrict_apply hA,
    Measure.restrict_apply hA, Measure.map_apply hm (hA.inter hB),
    Measure.map_apply hm (hA.inter hB), Measure.restrict_apply (hm (hA.inter hB))]
  congr 1
  exact inter_eq_left.2 fun z hz ↦ hBE z hz.2

/-- Source 720-721: the change of the scale from `s` to `s / κ` multiplies the rescaled points
by `κ`. -/
theorem rescaled_div (hκ : κ ≠ 0) (a : ℂ) (s θ : ℝ) {N : ℕ} (x : Fin N → ℂ) :
    rescaled a (s / κ) θ x = dilate κ (rescaled a s θ x) := by
  rw [rescaled, rescaled, ofTuple_eq_cfg, ofTuple_eq_cfg, dilate_cfg hκ]
  congr 1
  funext i
  push_cast
  rw [div_div_eq_mul_div]
  ring

theorem measurable_rescaled (a : ℂ) (s θ : ℝ) (N : ℕ) :
    Measurable (rescaled a s θ : (Fin N → ℂ) → PointMeasure ℂ) := by
  refine PointMeasure.measurable_ofTuple.comp (Measurable.of_eval fun j ↦ ?_)
  have : Measurable fun x : Fin N → ℂ ↦ x j := measurable_pi_apply j
  exact ((this.sub_const a).const_mul _).div_const _

theorem processLaw_div (hκ : κ ≠ 0) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) :
    processLaw w N a (s / κ) θ = (processLaw w N a s θ).map (dilate κ) := by
  rw [processLaw, processLaw, Measure.map_map (measurable_dilate κ) (measurable_rescaled a s θ N)]
  congr 1
  funext x
  exact rescaled_div hκ a s θ x

/-- Source 722-723: `ρ_{N,k}` is replaced by `κ^{-2k} ρ_{N,k}(· / κ)`. -/
theorem kPoint_div (κ : ℝ) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    kPoint w N a (s / κ) θ k z =
      (κ ^ (2 * k))⁻¹ * kPoint w N a s θ k fun i ↦ ((κ⁻¹ : ℝ) : ℂ) * z i := by
  have h1 (x : ℂ) : chart a (s / κ) θ x = chart a s θ (((κ⁻¹ : ℝ) : ℂ) * x) := by
    simp only [chart]; push_cast; ring
  have h2 : (s / κ) ^ (2 * k) = (κ ^ (2 * k))⁻¹ * s ^ (2 * k) := by rw [div_pow]; ring
  have h3 : 0 ≤ (κ ^ (2 * k))⁻¹ := inv_nonneg.2 ((even_two_mul k).pow_nonneg κ)
  simp only [kPoint, h1, h2, ENNReal.toReal_mul]
  rw [ENNReal.ofReal_mul h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal h3]
  ring

end AKMW.Processes

end
