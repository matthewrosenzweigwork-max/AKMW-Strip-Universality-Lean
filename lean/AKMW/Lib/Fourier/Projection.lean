module

public import AKMW.Lib.Fourier.Reproducing
public import AKMW.Defs.Kker
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# `K_λ` is the kernel of the orthogonal projection onto `√m_λ H_λ` (1642-1644)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {g : ℂ → ℂ}

theorem sqrt_mLim_mul_self (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) :
    (Real.sqrt (mLim S lam z) : ℂ) * Real.sqrt (mLim S lam z) = mLim S lam z := by
  rw [← ofReal_mul, Real.mul_self_sqrt (mLim_nonneg S lam z)]

theorem div_sqrt_mul (S : Set ℝ) (lam : ℝ≥0∞) (z a : ℂ) :
    a / (Real.sqrt (mLim S lam z) : ℂ) * mLim S lam z = Real.sqrt (mLim S lam z) * a := by
  rw [← sqrt_mLim_mul_self]
  by_cases h : (Real.sqrt (mLim S lam z) : ℂ) = 0
  · simp [h]
  · field_simp

theorem memLp_div_sqrt (hS : MeasurableSet S) (lam : ℝ≥0∞) (hg : MemLp g 2 area) :
    MemLp (fun z ↦ g z / (Real.sqrt (mLim S lam z) : ℂ)) 2 (massMeasure S lam) := by
  have hm := measurable_mLim hS lam
  have hae : AEStronglyMeasurable (fun z ↦ g z / (Real.sqrt (mLim S lam z) : ℂ)) area := by
    have : AEStronglyMeasurable (fun z ↦ ((Real.sqrt (mLim S lam z) : ℝ) : ℂ)⁻¹) area := by
      fun_prop
    exact (hg.aestronglyMeasurable.mul this).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])
  rw [massMeasure, memLp_two_iff (hae.mono_ac (withDensity_absolutelyContinuous _ _)), lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (hae.eNorm.pow_const 2)]
  refine lt_of_le_of_lt (lintegral_mono (g := fun z ↦ ‖g z‖ₑ ^ 2) fun z ↦ ?_) ?_
  · have h0 := mLim_nonneg S lam z
    simp only [Pi.mul_apply]
    rcases h0.eq_or_lt with h1 | h1
    · simp [← h1]
    · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul h0, norm_div, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt h0]
      exact ENNReal.ofReal_le_ofReal (by field_simp; exact le_rfl)
  · exact (memLp_two_iff hg.aestronglyMeasurable).1 hg

/-- `K_λ` is the kernel of the orthogonal projection onto `√m_λ ℋ_λ` in `L²(dA)` (1642-1644): for
`g ∈ L²(dA)`, `∫ K_λ(z, w) g(w) dA(w) = √m_λ(z) 𝓑 b(z)` for some `b` of finite norm, and
`g - √m_λ 𝓑 b` is orthogonal to `√m_λ ℋ_λ`. -/
theorem Kker_projection (hS : IsStripInterval S) (lam : ℝ≥0∞) (hg : MemLp g 2 area) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b < ⊤ ∧
      (∀ z, Integrable (fun w ↦ Kker S lam z w * g w) area ∧
        ∫ w, Kker S lam z w * g w ∂area = (Real.sqrt (mLim S lam z) : ℂ) * transform S b z) ∧
      ∀ b' : ℝ → ℂ, Measurable b' → bnormSq S lam b' < ⊤ →
        ∫ z, (g z - (Real.sqrt (mLim S lam z) : ℂ) * transform S b z) *
          conj ((Real.sqrt (mLim S lam z) : ℂ) * transform S b' z) ∂area = 0 := by
  have hSm := hS.measurableSet
  have hh := memLp_div_sqrt hSm lam hg
  set u : Lp ℂ 2 (massMeasure S lam) := hh.toLp _ with hu
  set T := (transformLI hS lam).toContinuousLinearMap with hT
  set v : Lp ℂ 2 (freqMeasure S lam) := ContinuousLinearMap.adjoint T u with hv
  have hvm := measurable_coeFn v
  have hvb := bnormSq_coeFn_lt_top hS v
  have hinner (k : ℝ → ℂ) (hk : Measurable k) (hk' : bnormSq S lam k < ⊤) :
      inner ℂ (((memLp_freqMeasure_iff hSm hk).2 hk').toLp k) v =
        ∫ z, g z / (Real.sqrt (mLim S lam z) : ℂ) * conj (transform S k z) ∂massMeasure S lam := by
    rw [hv, ContinuousLinearMap.adjoint_inner_right, hT, LinearIsometry.coe_toContinuousLinearMap,
      transformLI_toLp hS hk hk', hu, inner_toLp]
  refine ⟨v, hvm, hvb, fun z ↦ ?_, fun b' hb' hb'' ↦ ?_⟩
  · have hkm := measurable_kvec hSm lam z
    have hkb := bnormSq_kvec_lt_top hS lam z
    have hpt (w : ℂ) : Kker S lam z w * g w = (Real.sqrt (mLim S lam z) : ℂ) *
        (g w / (Real.sqrt (mLim S lam w) : ℂ) * conj (transform S (kvec S lam z) w) *
          (mLim S lam w : ℂ)) := by
      rw [← Lker_eq_transform, conj_Lker, mul_right_comm (g w / _), div_sqrt_mul, Kker,
        Real.sqrt_mul (mLim_nonneg S lam z)]
      push_cast; ring
    have hi := (integrable_massMeasure_iff (lam := lam) hSm).1
      (integrable_mul_conj hh (memLp_transform hS hkm hkb))
    simp only [hpt]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, ← integral_massMeasure hSm fun w ↦
      g w / (Real.sqrt (mLim S lam w) : ℂ) * conj (transform S (kvec S lam z) w),
      ← hinner _ hkm hkb]
    congr 1
    have h1 := inner_toLp (Lp.memLp v) ((memLp_freqMeasure_iff hSm hkm).2 hkb)
    rw [Lp.toLp_coeFn] at h1
    rw [h1, integral_freqMeasure hS, integral_mul_conj_kvec hS]
  · have hB' := memLp_transform hS hb' hb''
    have hB := memLp_transform hS hvm hvb
    have hpt (z : ℂ) : (g z - (Real.sqrt (mLim S lam z) : ℂ) * transform S v z) *
        conj ((Real.sqrt (mLim S lam z) : ℂ) * transform S b' z) =
        (g z / (Real.sqrt (mLim S lam z) : ℂ) * conj (transform S b' z) -
          transform S v z * conj (transform S b' z)) * (mLim S lam z : ℂ) := by
      rw [sub_mul (g z / _ * _), mul_right_comm (g z / _), div_sqrt_mul, map_mul, conj_ofReal,
        ← sqrt_mLim_mul_self]
      ring
    simp only [hpt]
    rw [← integral_massMeasure hSm fun z ↦ g z / (Real.sqrt (mLim S lam z) : ℂ) *
      conj (transform S b' z) - transform S v z * conj (transform S b' z),
      integral_sub (integrable_mul_conj hh hB') (integrable_mul_conj hB hB'), ← hinner b' hb' hb'',
      ← inner_toLp hB hB', ← transformLI_toLp hS hvm hvb, ← transformLI_toLp hS hb' hb'',
      LinearIsometry.inner_map_map, Lp.toLp_coeFn, sub_self]

end AKMW.Fourier

end
