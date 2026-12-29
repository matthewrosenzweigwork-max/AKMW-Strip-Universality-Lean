module

public import AKMW.Lib.Fourier.Spectrum
public import AKMW.Lib.Fourier.Hilbert
public import AKMW.Lib.Fourier.StripKernel
public import AKMW.Defs.FourierU

/-!
# Printed intermediate claims about the limiting model

549-552, 817, 1251, 1300-1308, 1342 of the source.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞}

/-! ### Convexity of `J` (1342) -/

/-- 1342, `J_0` is convex, as a function `ℝ → [0, ∞]`; the same holds for every `λ`. -/
theorem eJ_convex (hS : MeasurableSet S) (lam : ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (s t : ℝ) :
    eJ S lam (a * s + b * t) ≤
      ENNReal.ofReal a * eJ S lam s + ENNReal.ofReal b * eJ S lam t := by
  have hm := (measurable_mLim hS lam).comp measurable_ofReal
  simp only [Function.comp_def] at hm
  rw [eJ_eq hS, eJ_eq hS, eJ_eq hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun x ↦ ?_
  have hx := mLim_nonneg S lam (x : ℂ)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := convexOn_exp.2 (mem_univ (2 * s * x - x ^ 2)) (mem_univ (2 * t * x - x ^ 2)) ha hb hab
  simp only [smul_eq_mul] at h
  have h1 : 2 * (a * s + b * t) * x - x ^ 2 =
      a * (2 * s * x - x ^ 2) + b * (2 * t * x - x ^ 2) := by
    linear_combination x ^ 2 * hab
  rw [h1]
  calc _ ≤ (a * Real.exp (2 * s * x - x ^ 2) + b * Real.exp (2 * t * x - x ^ 2)) *
        mLim S lam x := mul_le_mul_of_nonneg_right h hx
    _ = _ := by ring

/-- 1342, `J_0` is convex and finite on `2I°`; the same holds for every `λ`. -/
theorem convexOn_J (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    ConvexOn ℝ (freq S) (J S lam) ∧ ∀ t ∈ freq S, eJ S lam t < ⊤ := by
  have hfin := fun t (ht : t ∈ freq S) ↦ eJ_lt_top hS.measurableSet lam ht
  refine ⟨⟨fun s hs t ht a b ha hb hab ↦ ?_, fun s hs t ht a b ha hb hab ↦ ?_⟩, hfin⟩
  · rw [mem_freq] at *
    have h := hS.ordConnected.convex.interior hs ht ha hb hab
    simp only [smul_eq_mul] at h ⊢
    convert h using 1
    ring
  · have h1 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := a)) (hfin s hs)
    have h2 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := b)) (hfin t ht)
    have h := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨h1, h2⟩).ne
      (eJ_convex hS.measurableSet lam ha hb hab s t)
    rw [ENNReal.toReal_add h1.ne h2.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h
    exact h

/-! ### The lower bound for `J_∞ / J_1` (549-552) -/

/-- 549-552: there is `δ > 0` such that `[t - δ, t]` or `[t, t + δ]` lies in `2I` for every
`t ∈ 2I°`, and then `J_∞(t) / J_1(t) ≥ ∫_0^δ γ`. -/
theorem exists_integral_rgam_le_ratio (hS : IsStripInterval S) :
    ∃ δ > 0, ∀ t ∈ freq S,
      (Icc (t - δ) t ⊆ (fun u : ℝ ↦ 2 * u) '' S ∨ Icc t (t + δ) ⊆ (fun u : ℝ ↦ 2 * u) '' S) ∧
      ∫ u in (0 : ℝ)..δ, rgam u ≤ J S ⊤ t / J S 1 t := by
  obtain ⟨δ, hδ, h⟩ := hS.exists_length
  have himg (x : ℝ) : x ∈ (fun u : ℝ ↦ 2 * u) '' S ↔ x / 2 ∈ S :=
    ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu, fun hx ↦ ⟨x / 2, hx, by ring⟩⟩
  refine ⟨2 * δ, by positivity, fun t ht ↦ ?_⟩
  have h1 : Icc (t - 2 * δ) t ⊆ (fun u : ℝ ↦ 2 * u) '' S ∨
      Icc t (t + 2 * δ) ⊆ (fun u : ℝ ↦ 2 * u) '' S := by
    refine (h _ (half_mem ht)).imp (fun h2 x hx ↦ ?_) fun h2 x hx ↦ ?_
    · exact (himg x).2 (h2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · exact (himg x).2 (h2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨h1, ?_⟩
  have hi : Integrable fun u ↦ rgam (t - u) := integrable_rgam.comp_sub_left t
  have hmono (A : Set ℝ) (hA : A ⊆ (fun u : ℝ ↦ 2 * u) '' S) :
      ∫ u in A, rgam (t - u) ≤ ∫ u in (fun u : ℝ ↦ 2 * u) '' S, rgam (t - u) :=
    setIntegral_mono_set hi.integrableOn (ae_of_all _ fun u ↦ (rgam_pos _).le)
      (ae_of_all _ fun _ hu ↦ hA hu)
  rw [J_top_eq hS.measurableSet, mul_div_cancel_left₀ _ (J_one_pos S t).ne']
  rcases h1 with h1 | h1
  · refine le_trans (le_of_eq ?_) (hmono _ h1)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left rgam t, sub_self, sub_sub_cancel]
  · refine le_trans (le_of_eq ?_) (hmono _ h1)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have h2 (u : ℝ) : rgam (t - u) = rgam (u - t) := by rw [← rgam_neg, neg_sub]
    simp only [h2]
    rw [intervalIntegral.integral_comp_sub_right rgam t, sub_self, add_sub_cancel_left]

/-! ### The amplitude `H_λ` (817) -/

/-- 817: `H_λ(u) = e^{2b² - 2bu} / J_λ(2b - u) ≤ C_I e^{-u²/2}`. The constant depends neither on `λ`
nor on `b`, and `b` may be any real number. -/
theorem exists_amplitude_le (hS : IsStripInterval S) :
    ∃ C > 0, ∀ (lam : ℝ≥0∞) (b u : ℝ), 2 * b - u ∈ freq S →
      Real.exp (2 * b ^ 2 - 2 * b * u) / J S lam (2 * b - u) ≤ C * Real.exp (-u ^ 2 / 2) := by
  obtain ⟨c, hc, h⟩ := exists_le_J hS
  refine ⟨c⁻¹, inv_pos.2 hc, fun lam b u hu ↦ ?_⟩
  rw [div_le_iff₀ (J_pos hS lam hu)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h lam _ hu) (by positivity))
  rw [show c⁻¹ * Real.exp (-u ^ 2 / 2) * (c * Real.exp ((2 * b - u) ^ 2 / 2)) =
    c⁻¹ * c * (Real.exp (-u ^ 2 / 2) * Real.exp ((2 * b - u) ^ 2 / 2)) by ring,
    inv_mul_cancel₀ hc.ne', one_mul, ← Real.exp_add]
  congr 1; ring

/-! ### `H_λ` is a Hilbert space (1251) -/

/-- 1251: `H_λ`, the set of classes in `L²(m_λ dA)` of the functions `𝓑 b` with `‖b‖_λ < ∞`, is
complete, hence closed. The norm of `𝓑 b` there is `‖b‖_λ` by `eLpNorm_transform_sq`. -/
theorem isComplete_transform_image (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    IsComplete {u : Lp ℂ 2 (massMeasure S lam) | ∃ b : ℝ → ℂ, Measurable b ∧
      bnormSq S lam b < ⊤ ∧ u =ᵐ[massMeasure S lam] transform S b} ∧
    IsClosed {u : Lp ℂ 2 (massMeasure S lam) | ∃ b : ℝ → ℂ, Measurable b ∧
      bnormSq S lam b < ⊤ ∧ u =ᵐ[massMeasure S lam] transform S b} := by
  have h : {u : Lp ℂ 2 (massMeasure S lam) | ∃ b : ℝ → ℂ, Measurable b ∧
      bnormSq S lam b < ⊤ ∧ u =ᵐ[massMeasure S lam] transform S b} =
      range (transformLI hS lam) := by
    ext u
    constructor
    · rintro ⟨b, hb, hfin, hu⟩
      refine ⟨((memLp_freqMeasure_iff hS.measurableSet hb).2 hfin).toLp b, ?_⟩
      rw [transformLI_toLp hS hb hfin]
      exact Lp.ext ((MemLp.coeFn_toLp _).trans hu.symm)
    · rintro ⟨v, rfl⟩
      exact ⟨v, measurable_coeFn v, bnormSq_coeFn_lt_top hS v, coeFn_transformLI hS v⟩
  have hc : IsComplete (range (transformLI hS lam)) :=
    (transformLI hS lam).isometry.isUniformInducing.isComplete_range
  rw [h]
  exact ⟨hc, hc.isClosed⟩

/-! ### `b ∈ L²_loc` (1300-1308) -/

/-- 1300-1308: the distribution `b = ĝ(0, ·)` of `partial_fourier` is a function in `L²_loc(ℝ)`,
if `f` has finite norm in `L²(m_λ dA)`. -/
theorem exists_locally_sq_integrable_spectrum (hS : IsStripInterval S) (lam : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C A : ℝ}
    (hgrowth : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area < ⊤) :
    ∃ b : ℝ → ℂ, Measurable b ∧
      (∀ K : Set ℝ, IsCompact K → MemLp b 2 (volume.restrict K)) ∧
      ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ y : ℝ, (exp ((y * I : ℂ) ^ 2 / 2) * f (y * I)) * fourierU η y = ∫ t : ℝ, b t * η t := by
  have hSm := hS.measurableSet
  have hgc := (differentiable_gfun hf).continuous
  have hU (η : ℝ → ℂ) (y : ℝ) : fourierU η y = laplaceU η (y * I) := by
    simp only [fourierU, laplaceU, mul_comm (y : ℂ) I]
  -- one line with finite norm
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_eq_lines hSm lam hf.continuous] at hL2
    have hL3 := (ENNReal.mul_lt_top_iff.1 hL2).elim (·.2) fun h ↦ h.elim
      (fun h0 ↦ absurd h0 (by simp [Real.pi_pos])) fun h0 ↦ h0 ▸ ENNReal.zero_lt_top
    have hj : Measurable fun x : ℝ ↦ ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 := by
      have : Measurable fun p : ℝ × ℝ ↦ ‖gfun f (p.1 + p.2 * I)‖ₑ ^ 2 :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ gfun f (p.1 + p.2 * I)).measurable.eNorm.pow_const 2
      exact this.lintegral_prod_right'
    have hm : Measurable fun x : ℝ ↦ mLim S lam (x : ℂ) :=
      (measurable_mLim hSm lam).comp measurable_ofReal
    have h1 := ae_restrict_of_ae (s := S) (ae_lt_top (by fun_prop) hL3.ne)
    have h2 : volume.restrict S ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (Measure.measure_pos_of_nonempty_interior volume hS.interior).ne'
    have : (ae (volume.restrict S)).NeBot := ae_neBot.2 h2
    obtain ⟨x, hx, hxS⟩ := (h1.and (ae_restrict_mem hSm)).exists
    refine ⟨x, (ENNReal.mul_lt_top_iff.1 hx).elim (·.2) fun h ↦ h.elim (fun h0 ↦ ?_)
      fun h0 ↦ h0 ▸ ENNReal.zero_lt_top⟩
    rw [mLim_ofReal_of_mem _ hxS, ENNReal.ofReal_eq_zero] at h0
    exact absurd h0 (not_le.2 (by positivity))
  have hLx : MemLp (fun y : ℝ ↦ gfun f (x + y * I)) 2 :=
    (memLp_two_iff (by fun_prop : Continuous fun y : ℝ ↦ gfun f (x + y * I)).aestronglyMeasurable).2 hx
  obtain ⟨β, hβm, hβn, hβp, -⟩ := exists_l2_fourier hLx
  have hβ2 : MemLp β 2 := by rwa [memLp_two_iff hβm.aestronglyMeasurable, hβn]
  refine ⟨fun t ↦ exp ((-x : ℝ) * (t : ℂ)) * β t, by fun_prop, fun K hK ↦ ?_, fun η hη hc ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (f := fun t : ℝ ↦ exp ((-x : ℝ) * (t : ℂ))) (by fun_prop)
    refine (hβ2.mono_measure Measure.restrict_le_self).of_le_mul (c := B)
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)
  · have h1 := partial_fourier_shift S hf hgrowth hη hc 0 x
    have h2 (y : ℝ) : laplaceU η (y * I - (0 - x : ℝ)) =
        laplaceU (fun t ↦ exp ((-x : ℝ) * (t : ℂ)) * η t) (y * I) := by
      rw [laplaceU_exp_mul, zero_sub]
    simp only [h2] at h1
    rw [hβp _ ((contDiff_cexp_mul _).mul hη) hc.mul_left] at h1
    simp only [ofReal_zero, zero_add, gfun] at h1
    simp only [hU]
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    ring

end AKMW.Fourier

end
