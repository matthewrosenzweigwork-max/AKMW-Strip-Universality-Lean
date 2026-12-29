module

public import AKMW.Lib.Fourier.Transform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# `B` as a linear isometry of Hilbert spaces

`L²(1_{2I°} J_λ dt / π) → L²(m_λ dA)`, and the polarized identity.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b k : ℝ → ℂ}

/-- The measure `1_{2I°} J_λ dt / π`. -/
@[expose] noncomputable def freqMeasure (S : Set ℝ) (lam : ℝ≥0∞) : Measure ℝ :=
  (volume.restrict (freq S)).withDensity fun t ↦ ENNReal.ofReal Real.pi⁻¹ * eJ S lam t

/-- The measure `m_λ dA`. -/
@[expose] noncomputable def massMeasure (S : Set ℝ) (lam : ℝ≥0∞) : Measure ℂ :=
  area.withDensity fun z ↦ ENNReal.ofReal (mLim S lam z)

theorem measurable_freqDensity (hS : MeasurableSet S) (lam : ℝ≥0∞) :
    Measurable fun t ↦ ENNReal.ofReal Real.pi⁻¹ * eJ S lam t :=
  (measurable_eJ hS lam).const_mul _

theorem eLpNorm_freqMeasure_sq (hS : MeasurableSet S) (lam : ℝ≥0∞) (hb : Measurable b) :
    eLpNorm b 2 (freqMeasure S lam) ^ 2 = bnormSq S lam b := by
  rw [eLpNorm_two_sq hb.aestronglyMeasurable, freqMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_freqDensity hS lam) (by fun_prop), bnormSq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t ↦ ?_
  simp only [Pi.mul_apply]
  ring

theorem eLpNorm_transform_sq (hS : MeasurableSet S) (lam : ℝ≥0∞) (hb : Measurable b)
    (h : gaussSq S b < ⊤) :
    eLpNorm (transform S b) 2 (massMeasure S lam) ^ 2 = bnormSq S lam b := by
  have hm := measurable_mLim hS lam
  have := (differentiable_transform hb h).continuous.measurable
  rw [← lintegral_transform hS lam hb h, eLpNorm_two_sq this.aestronglyMeasurable, massMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun t ↦ ?_
  simp only [Pi.mul_apply, mul_comm]

theorem memLp_freqMeasure_iff (hS : MeasurableSet S) (hb : Measurable b) :
    MemLp b 2 (freqMeasure S lam) ↔ bnormSq S lam b < ⊤ := by
  rw [← eLpNorm_freqMeasure_sq hS lam hb, memLp_two_iff hb.aestronglyMeasurable,
    eLpNorm_two_sq hb.aestronglyMeasurable]

theorem memLp_transform (hS : IsStripInterval S) (hb : Measurable b) (h : bnormSq S lam b < ⊤) :
    MemLp (transform S b) 2 (massMeasure S lam) := by
  have hg := gaussSq_lt_top hS h
  have hm := (differentiable_transform hb hg).continuous.aestronglyMeasurable
    (μ := massMeasure S lam)
  rwa [memLp_two_iff hm, ← eLpNorm_two_sq hm, eLpNorm_transform_sq hS.measurableSet lam hb hg]

theorem ae_restrict_of_ae_freqMeasure (hS : IsStripInterval S) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂freqMeasure S lam, p t) : ∀ᵐ t ∂volume.restrict (freq S), p t := by
  refine (withDensity_absolutelyContinuous'
    (measurable_freqDensity hS.measurableSet lam).aemeasurable ?_).ae_le h
  filter_upwards [ae_restrict_mem (isOpen_freq S).measurableSet] with t ht
  exact mul_ne_zero (by simp [Real.pi_pos]) (eJ_pos hS lam ht).ne'

theorem transform_congr (h : ∀ᵐ t ∂volume.restrict (freq S), b t = k t) :
    transform S b = transform S k := by
  funext z
  rw [transform, transform]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

theorem measurable_coeFn {μ : Measure ℝ} (u : Lp ℂ 2 μ) : Measurable (u : ℝ → ℂ) :=
  (Lp.stronglyMeasurable u).measurable

theorem bnormSq_coeFn_lt_top (hS : IsStripInterval S) (u : Lp ℂ 2 (freqMeasure S lam)) :
    bnormSq S lam u < ⊤ :=
  (memLp_freqMeasure_iff hS.measurableSet (measurable_coeFn u)).1 (Lp.memLp u)

/-- `B : L²(1_{2I°} J_λ dt / π) → L²(m_λ dA)`. -/
noncomputable def transformLI (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    Lp ℂ 2 (freqMeasure S lam) →ₗᵢ[ℂ] Lp ℂ 2 (massMeasure S lam) where
  toFun u := (memLp_transform hS (measurable_coeFn u) (bnormSq_coeFn_lt_top hS u)).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z ↦ ?_)
    rw [transform_congr (ae_restrict_of_ae_freqMeasure hS (Lp.coeFn_add u v))]
    have hu := integrableOn_exp_mul (measurable_coeFn u)
      (gaussSq_lt_top hS (bnormSq_coeFn_lt_top hS u)) z
    have hv := integrableOn_exp_mul (measurable_coeFn v)
      (gaussSq_lt_top hS (bnormSq_coeFn_lt_top hS v)) z
    simp only [transform, Pi.add_apply, mul_add]
    rw [integral_add hu hv, mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z ↦ ?_)
    rw [transform_congr (ae_restrict_of_ae_freqMeasure hS (Lp.coeFn_smul c u))]
    simp only [transform, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    rw [integral_const_mul]
    ring
  norm_map' u := by
    have h1 := eLpNorm_transform_sq hS.measurableSet lam (measurable_coeFn u)
      (gaussSq_lt_top hS (bnormSq_coeFn_lt_top hS u))
    have h2 := eLpNorm_freqMeasure_sq hS.measurableSet lam (measurable_coeFn u)
    -- the linear map is still being built, so unfold its application
    change ‖(memLp_transform hS (measurable_coeFn u) (bnormSq_coeFn_lt_top hS u)).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact (ENNReal.pow_right_strictMono two_ne_zero).injective (h1.trans h2.symm)

theorem transformLI_toLp (hS : IsStripInterval S) (hb : Measurable b)
    (h : bnormSq S lam b < ⊤) :
    transformLI hS lam (((memLp_freqMeasure_iff hS.measurableSet hb).2 h).toLp b) =
      (memLp_transform hS hb h).toLp _ := by
  refine MemLp.toLp_congr (memLp_transform hS (measurable_coeFn _) (bnormSq_coeFn_lt_top hS _)) _ (ae_of_all _ fun z ↦ ?_)
  rw [transform_congr (ae_restrict_of_ae_freqMeasure hS (MemLp.coeFn_toLp _))]

theorem coeFn_transformLI (hS : IsStripInterval S) (u : Lp ℂ 2 (freqMeasure S lam)) :
    transformLI hS lam u =ᵐ[massMeasure S lam] transform S u :=
  MemLp.coeFn_toLp (memLp_transform hS (measurable_coeFn u) (bnormSq_coeFn_lt_top hS u))

theorem integrable_massMeasure_iff (hS : MeasurableSet S) {F : ℂ → ℂ} :
    Integrable F (massMeasure S lam) ↔ Integrable (fun z ↦ F z * (mLim S lam z : ℂ)) area := by
  have hm := measurable_mLim hS lam
  rw [massMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (mLim_nonneg S lam z), real_smul, mul_comm]

theorem integral_massMeasure (hS : MeasurableSet S) (F : ℂ → ℂ) :
    ∫ z, F z ∂massMeasure S lam = ∫ z, F z * (mLim S lam z : ℂ) ∂area := by
  have hm := measurable_mLim hS lam
  rw [massMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (mLim_nonneg S lam z), real_smul, mul_comm]

theorem integral_freqMeasure (hS : IsStripInterval S) (F : ℝ → ℂ) :
    ∫ t, F t ∂freqMeasure S lam =
      (Real.pi : ℂ)⁻¹ * ∫ t in freq S, F t * (J S lam t : ℂ) := by
  rw [freqMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_freqDensity hS.measurableSet lam), ← integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 Real.pi_pos).le, real_smul, J]
    push_cast; ring
  · filter_upwards [ae_restrict_mem (isOpen_freq S).measurableSet] with t ht
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (eJ_lt_top hS.measurableSet lam ht)

theorem integrable_mul_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ f x * conj (g x)) μ := by
  have hg' : MemLp (fun x ↦ conj (g x)) 2 μ := hg.star
  exact hf.integrable_mul hg'

theorem inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hg.toLp g) (hf.toLp f) = ∫ x, f x * conj (g x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-- The polarized isometry. -/
theorem integral_transform_mul_conj (hS : IsStripInterval S) (hb : Measurable b)
    (hk : Measurable k) (hb' : bnormSq S lam b < ⊤) (hk' : bnormSq S lam k < ⊤) :
    Integrable (fun z ↦ transform S b z * conj (transform S k z) * (mLim S lam z : ℂ)) area ∧
    ∫ z, transform S b z * conj (transform S k z) * (mLim S lam z : ℂ) ∂area =
      (Real.pi : ℂ)⁻¹ * ∫ t in freq S, b t * conj (k t) * (J S lam t : ℂ) := by
  have h1 := memLp_transform hS hb hb'
  have h2 := memLp_transform hS hk hk'
  refine ⟨(integrable_massMeasure_iff hS.measurableSet).1 (integrable_mul_conj h1 h2), ?_⟩
  rw [← integral_massMeasure hS.measurableSet fun z ↦ transform S b z * conj (transform S k z),
    ← inner_toLp h1 h2, ← transformLI_toLp hS hb hb', ← transformLI_toLp hS hk hk',
    LinearIsometry.inner_map_map, inner_toLp, integral_freqMeasure hS]

end AKMW.Fourier

end
