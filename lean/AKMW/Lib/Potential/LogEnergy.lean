module

public import AKMW.Lib.Potential.GaussianEnergy
public import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic

/-!
# The logarithmic energy is strictly concave (used for paper 195-200)

For compactly supported probability measures of finite logarithmic energy,
`∬ log |z - w| d(μ - ν)² ≤ 0`, with equality only for `μ = ν`. The representation of the logarithm
by Gaussians is the one-dimensional one, applied to the distance `|z - w|`.
-/

open MeasureTheory Set Complex

public section

namespace AKMW.Potential

variable {μ ν : Measure ℂ}

/-- The logarithm of the distance as an integral of Gaussian energies. -/
theorem integral_gaussEnergy_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : ∀ᵐ x ∂μ.prod ν, x.1 ≠ x.2)
    (hl : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod ν)) :
    IntegrableOn (fun s : ℝ ↦ s⁻¹ * (gaussEnergy s μ ν - Real.exp (-s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s⁻¹ * (gaussEnergy s μ ν - Real.exp (-s)) =
        -2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod ν := by
  let T : ℂ × ℂ → ℝ × ℝ := fun x ↦ (‖x.1 - x.2‖, 0)
  have hT : Measurable T := by fun_prop
  set α := (μ.prod ν).map T with hα
  have hprob : IsProbabilityMeasure α := by
    rw [hα]; infer_instance
  have hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2 := by
    have hms : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [hα, ae_map_iff hT.aemeasurable hms]
    exact hd.mono fun x hx ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hm : Measurable fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2| := by fun_prop
  have hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) α := by
    rw [hα, integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable]
    refine hl.congr (.of_forall fun x ↦ ?_)
    simp [T]
  have h1 : ∀ s : ℝ, ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α = gaussEnergy s μ ν := by
    intro s
    have hms : Measurable fun z : ℝ × ℝ ↦ Real.exp (-(s * (z.1 - z.2) ^ 2)) := by fun_prop
    rw [hα, integral_map hT.aemeasurable hms.aestronglyMeasurable, gaussEnergy]
    simp only [T, sub_zero]
  have h2 : ∫ z, Real.log |z.1 - z.2| ∂α = ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod ν := by
    rw [hα, integral_map hT.aemeasurable hm.aestronglyMeasurable]
    simp only [T, sub_zero, abs_norm]
  have h3 := integrableOn_inv_mul_integral_exp_neg_mul_sq_sub hdiag hlog
  have h4 := integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub hdiag hlog
  simp only [h1, h2, probReal_univ, one_mul] at h3 h4
  exact ⟨h3, h4⟩

/-- Off-diagonal: a product with a measure without atoms does not charge the diagonal. -/
theorem ae_ne_of_noAtom [SFinite μ] [SFinite ν] (hν : ∀ z, ν {z} = 0) :
    ∀ᵐ x ∂μ.prod ν, x.1 ≠ x.2 := by
  have h1 : MeasurableSet {x : ℂ × ℂ | x.1 ≠ x.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae h1).2 (.of_forall fun z ↦ ?_)
  rw [ae_iff]
  simpa [eq_comm] using hν z

/-- **Strict concavity of the logarithmic energy**: if `∬ log |z - w| d(μ - ν)² ≥ 0` for
probability measures without atoms and with integrable logarithms, then `μ = ν`. -/
theorem eq_of_logEnergy_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : ∀ z, μ {z} = 0) (hν0 : ∀ z, ν {z} = 0)
    (hμ : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod μ))
    (hν : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (ν.prod ν))
    (hμν : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod ν))
    (h : 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod ν ≤
      (∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ) + ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod ν) : μ = ν := by
  obtain ⟨i1, e1⟩ := integral_gaussEnergy_sub (ae_ne_of_noAtom hμ0) hμ
  obtain ⟨i2, e2⟩ := integral_gaussEnergy_sub (ae_ne_of_noAtom hν0) hν
  obtain ⟨i3, e3⟩ := integral_gaussEnergy_sub (ae_ne_of_noAtom hν0) hμν
  set D : ℝ → ℝ := fun s ↦ s⁻¹ *
    (gaussEnergy s μ μ + gaussEnergy s ν ν - 2 * gaussEnergy s μ ν) with hD
  have hDe : ∀ s, D s = s⁻¹ * (gaussEnergy s μ μ - Real.exp (-s)) +
      s⁻¹ * (gaussEnergy s ν ν - Real.exp (-s)) -
      2 * (s⁻¹ * (gaussEnergy s μ ν - Real.exp (-s))) := fun s ↦ by simp only [hD]; ring
  have hDi : IntegrableOn D (Ioi 0) :=
    ((i1.add i2).sub (i3.const_mul 2)).congr (.of_forall fun s ↦ (hDe s).symm)
  have hD0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ D s := fun s hs ↦
    mul_nonneg (inv_nonneg.2 (le_of_lt hs)) (gaussEnergy_nonneg hs)
  have hDint : ∫ s in Ioi (0 : ℝ), D s ≤ 0 := by
    simp only [hDe]
    have h5 := integral_sub (i1.add i2) (i3.const_mul 2)
    simp only [Pi.add_apply] at h5
    rw [h5, integral_add i1 i2, integral_const_mul, e1, e2, e3]
    linarith
  have hae : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ D s :=
    (ae_restrict_mem measurableSet_Ioi).mono hD0
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hae hDi).1
    (le_antisymm hDint (integral_nonneg_of_ae hae))
  have hne : (volume.restrict (Ioi (0 : ℝ))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero
  have := ae_neBot.2 hne
  obtain ⟨s, hs1, hs2⟩ := (hzero.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hs2' : (0 : ℝ) < s := hs2
  exact eq_of_gaussEnergy_eq_zero hs2' ((mul_eq_zero.1 hs1).resolve_left (inv_ne_zero hs2'.ne'))

end AKMW.Potential

end
