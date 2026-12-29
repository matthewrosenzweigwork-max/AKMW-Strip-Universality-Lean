module

public import AKMW.Defs.EJ
public import AKMW.Defs.J
public import AKMW.Defs.Freq
public import AKMW.Defs.MLim
public import AKMW.Defs.PsiLim
public import AKMW.Defs.IsStripInterval
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The weights `m_λ` and `J_λ`

`J_λ(t) = ∫ e^{2tx - x²} m_λ(x) dx`, for all `0 ≤ λ ≤ ∞`, and consequences.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {t x y : ℝ}

theorem continuous_dI (S : Set ℝ) : Continuous (dI S) := continuous_infDist_pt S

theorem dI_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ dI S x := infDist_nonneg

theorem dI_of_mem (h : x ∈ S) : dI S x = 0 := infDist_zero_of_mem h

theorem dI_le (h : y ∈ S) (x : ℝ) : dI S x ≤ |x - y| := by
  rw [← Real.dist_eq]
  exact infDist_le_dist_of_mem h

theorem isOpen_freq (S : Set ℝ) : IsOpen (freq S) :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap _ isOpen_interior

theorem mem_freq : t ∈ freq S ↔ t / 2 ∈ interior S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro h
    exact ⟨t / 2, h, by ring⟩

theorem mLim_top (S : Set ℝ) (z : ℂ) :
    mLim S ⊤ z = (strip S).indicator (fun z ↦ Real.exp (-‖z‖ ^ 2)) z := by simp [mLim]

theorem mLim_of_ne_top (S : Set ℝ) (h : lam ≠ ⊤) (z : ℂ) :
    mLim S lam z = Real.exp (-‖z‖ ^ 2 + 2 * (1 - lam.toReal) * dI S z.re ^ 2) := by
  simp [mLim, h]

theorem norm_sq_ofReal_add (x y : ℝ) : ‖(x + y * I : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

theorem mLim_nonneg (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) : 0 ≤ mLim S lam z := by
  by_cases h : lam = ⊤
  · subst h
    rw [mLim_top]
    exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  · rw [mLim_of_ne_top S h]
    positivity

theorem dI_ofReal_re (x y : ℝ) : (x + y * I : ℂ).re = x := by simp

theorem mLim_add_mul_I (S : Set ℝ) (lam : ℝ≥0∞) (x y : ℝ) :
    mLim S lam (x + y * I) = Real.exp (-y ^ 2) * mLim S lam x := by
  have h1 : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by simp
  by_cases h : lam = ⊤
  · subst h
    rw [mLim_top, mLim_top]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem (by simpa [strip] using hx), indicator_of_mem (by simpa [strip] using hx),
        norm_sq_ofReal_add, h1, ← Real.exp_add]
      congr 1; ring
    · rw [indicator_of_notMem (by simpa [strip] using hx),
        indicator_of_notMem (by simpa [strip] using hx), mul_zero]
  · rw [mLim_of_ne_top S h, mLim_of_ne_top S h, norm_sq_ofReal_add, h1, dI_ofReal_re, ofReal_re,
      ← Real.exp_add]
    congr 1; ring

theorem mLim_ofReal_of_mem (lam : ℝ≥0∞) (hx : x ∈ S) : mLim S lam x = Real.exp (-x ^ 2) := by
  have h1 : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by simp
  by_cases h : lam = ⊤
  · subst h
    rw [mLim_top, indicator_of_mem (by simpa [strip] using hx), h1]
  · rw [mLim_of_ne_top S h, h1, ofReal_re, dI_of_mem hx]
    simp

theorem mLim_ofReal_top_of_notMem (hx : x ∉ S) : mLim S ⊤ x = 0 := by
  rw [mLim_top, indicator_of_notMem (by simpa [strip] using hx)]

theorem mLim_ofReal_of_ne_top (S : Set ℝ) (h : lam ≠ ⊤) (x : ℝ) :
    mLim S lam x = Real.exp (-x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2) := by
  rw [mLim_of_ne_top S h, ofReal_re]
  simp

/-- `m_λ` decreases from `λ = 0` to `λ = ∞`. -/
theorem mLim_top_le (S : Set ℝ) (lam : ℝ≥0∞) (x : ℝ) : mLim S ⊤ x ≤ mLim S lam x := by
  by_cases hx : x ∈ S
  · rw [mLim_ofReal_of_mem _ hx, mLim_ofReal_of_mem _ hx]
  · rw [mLim_ofReal_top_of_notMem hx]
    exact mLim_nonneg _ _ _

theorem mLim_le_zero (S : Set ℝ) (lam : ℝ≥0∞) (x : ℝ) : mLim S lam x ≤ mLim S 0 x := by
  by_cases h : lam = ⊤
  · exact h ▸ mLim_top_le S 0 x
  · rw [mLim_ofReal_of_ne_top S h, mLim_ofReal_of_ne_top S ENNReal.zero_ne_top]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ lam.toReal * dI S x ^ 2 := by positivity
    simp only [ENNReal.toReal_zero]
    nlinarith

theorem measurable_mLim (hS : MeasurableSet S) (lam : ℝ≥0∞) : Measurable (mLim S lam) := by
  by_cases h : lam = ⊤
  · subst h
    have : mLim S ⊤ = (strip S).indicator (fun z ↦ Real.exp (-‖z‖ ^ 2)) := funext (mLim_top S)
    rw [this]
    exact (by fun_prop : Measurable fun z : ℂ ↦ Real.exp (-‖z‖ ^ 2)).indicator
      (Complex.measurable_re hS)
  · have : mLim S lam = fun z ↦ Real.exp (-‖z‖ ^ 2 + 2 * (1 - lam.toReal) * dI S z.re ^ 2) :=
      funext (mLim_of_ne_top S h)
    rw [this]
    have := (continuous_dI S).measurable
    fun_prop

/-- One formula for `J_λ`, `0 ≤ λ ≤ ∞`. -/
theorem eJ_eq (hS : MeasurableSet S) (lam : ℝ≥0∞) (t : ℝ) :
    eJ S lam t = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) := by
  by_cases h : lam = ⊤
  · subst h
    simp only [eJ, ite_true]
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, mLim_ofReal_of_mem _ hx, ← Real.exp_add]
      congr 2; ring
    · rw [indicator_of_notMem hx, mLim_ofReal_top_of_notMem hx, mul_zero, ENNReal.ofReal_zero]
  · simp only [eJ, h, ite_false]
    refine lintegral_congr fun x ↦ ?_
    rw [mLim_ofReal_of_ne_top S h, ← Real.exp_add]
    congr 2; ring

theorem eJ_top_le (hS : MeasurableSet S) (lam : ℝ≥0∞) (t : ℝ) : eJ S ⊤ t ≤ eJ S lam t := by
  rw [eJ_eq hS, eJ_eq hS]
  gcongr
  exact mLim_top_le S lam _

theorem eJ_le_zero (hS : MeasurableSet S) (lam : ℝ≥0∞) (t : ℝ) : eJ S lam t ≤ eJ S 0 t := by
  rw [eJ_eq hS, eJ_eq hS]
  gcongr
  exact mLim_le_zero S lam _

theorem measurable_eJ (hS : MeasurableSet S) (lam : ℝ≥0∞) : Measurable (eJ S lam) := by
  have : eJ S lam = fun t ↦ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) :=
    funext (eJ_eq hS lam)
  rw [this]
  refine Measurable.lintegral_prod_right' (ν := volume)
    (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (2 * p.1 * p.2 - p.2 ^ 2) * mLim S lam p.2)) ?_
  have h : Measurable fun p : ℝ × ℝ ↦ mLim S lam (p.2 : ℂ) :=
    (measurable_mLim hS lam).comp (Complex.measurable_ofReal.comp measurable_snd)
  fun_prop

theorem measurable_J (hS : MeasurableSet S) (lam : ℝ≥0∞) : Measurable (J S lam) :=
  (measurable_eJ hS lam).ennreal_toReal

theorem _root_.AKMW.IsStripInterval.measurableSet (hS : IsStripInterval S) : MeasurableSet S :=
  hS.closed.measurableSet

/-! ### Upper bounds -/

theorem exponent_zero_le {u δ : ℝ} (hδ : 0 ≤ δ) (h : closedBall u δ ⊆ S) (x : ℝ) :
    2 * (2 * u) * x - 2 * x ^ 2 + 2 * dI S x ^ 2 ≤ 2 * u ^ 2 + 2 * δ ^ 2 - 4 * δ * |x - u| := by
  have h0 := dI_nonneg S x
  have hsq : |x - u| ^ 2 = (x - u) ^ 2 := sq_abs _
  rcases le_or_gt |x - u| δ with hx | hx
  · rw [dI_of_mem (h (by simpa [Real.dist_eq] using hx))]
    nlinarith [sq_nonneg (|x - u| - δ)]
  · have hd : dI S x ≤ |x - u| - δ := by
      rcases le_total 0 (x - u) with hu | hu
      · refine (dI_le (h (?_ : u + δ ∈ closedBall u δ)) x).trans ?_
        · simp [abs_of_nonneg hδ]
        · rw [abs_of_nonneg hu] at hx ⊢
          rw [abs_of_nonneg (by linarith)]; linarith
      · refine (dI_le (h (?_ : u - δ ∈ closedBall u δ)) x).trans ?_
        · simp [abs_of_nonneg hδ]
        · rw [abs_of_nonpos hu] at hx ⊢
          rw [abs_of_nonpos (by linarith)]; linarith
    nlinarith

theorem lintegral_exp_neg_abs_lt_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(4 * δ * |x|))) < ⊤ := by
  have : Integrable fun x : ℝ ↦ Real.exp (-(4 * δ * |x|)) := by
    refine (integrable_of_integral_eq_one (f := fun x : ℝ ↦ 2 * δ * Real.exp (-(4 * δ * |x|)))
      ?_).const_mul (2 * δ)⁻¹ |>.congr (ae_of_all _ fun x ↦ by field_simp)
    rw [integral_const_mul, integral_comp_abs (f := fun x ↦ Real.exp (-(4 * δ * x)))]
    have := integral_exp_mul_Ioi (a := -(4 * δ)) (by linarith) 0
    simp only [neg_mul] at this
    rw [this]
    simp
    field_simp
    norm_num
  exact this.lintegral_lt_top

theorem eJ_zero_le {u δ : ℝ} (hS : MeasurableSet S) (hδ : 0 ≤ δ) (h : closedBall u δ ⊆ S) :
    eJ S 0 (2 * u) ≤ ENNReal.ofReal (Real.exp (2 * u ^ 2 + 2 * δ ^ 2)) *
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(4 * δ * |x|))) := by
  rw [eJ_eq hS, ← lintegral_sub_right_eq_self
    (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(4 * δ * |x|)))) u,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    mLim_ofReal_of_ne_top S ENNReal.zero_ne_top, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := exponent_zero_le hδ h x
  simp only [ENNReal.toReal_zero]
  linarith

/-- `J_λ` is bounded on compact subsets of `2I°`, uniformly in `λ`. -/
theorem exists_eJ_le (hS : MeasurableSet S) {K : Set ℝ} (hK : IsCompact K) (hKS : K ⊆ freq S) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (lam : ℝ≥0∞), ∀ t ∈ K, eJ S lam t ≤ M := by
  have hK' : IsCompact ((fun t : ℝ ↦ t / 2) '' K) := hK.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hK'.exists_cthickening_subset_open isOpen_interior
    (by rintro _ ⟨t, ht, rfl⟩; exact mem_freq.1 (hKS ht))
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  refine ⟨ENNReal.ofReal (Real.exp (2 * R ^ 2 + 2 * δ ^ 2)) *
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(4 * δ * |x|))),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_exp_neg_abs_lt_top hδ), fun lam t ht ↦ ?_⟩
  have hmem : t / 2 ∈ (fun t : ℝ ↦ t / 2) '' K := ⟨t, ht, rfl⟩
  have h1 := eJ_zero_le (u := t / 2) hS hδ.le
    ((closedBall_subset_cthickening hmem δ).trans (hsub.trans interior_subset))
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  refine (eJ_le_zero hS lam t).trans (h1.trans ?_)
  have h2 := hR _ hmem
  rw [Real.norm_eq_abs] at h2
  have h3 : (t / 2) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  gcongr

theorem eJ_lt_top (hS : MeasurableSet S) (lam : ℝ≥0∞) (ht : t ∈ freq S) : eJ S lam t < ⊤ := by
  obtain ⟨M, hM, h⟩ := exists_eJ_le hS (isCompact_singleton (x := t)) (by simpa using ht)
  exact (h lam t rfl).trans_lt hM

/-- For `λ > 0`, `J_λ` is finite on `2I`, endpoints included. -/
theorem eJ_lt_top_of_mem (hS : MeasurableSet S) (h0 : lam ≠ 0) {u : ℝ} (hu : u ∈ S) :
    eJ S lam (2 * u) < ⊤ := by
  wlog h : lam ≠ ⊤ generalizing lam
  · exact (eJ_top_le hS 1 _).trans_lt (this one_ne_zero ENNReal.one_ne_top) |>.trans_le' (by
      rw [not_not.1 h])
  set c : ℝ := min lam.toReal 1 with hc
  have hc0 : 0 < c := lt_min (ENNReal.toReal_pos h0 h) one_pos
  have hint : Integrable fun x : ℝ ↦ Real.exp (2 * u ^ 2) * Real.exp (-(2 * c) * (x - u) ^ 2) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * c)).comp_sub_right u).const_mul _
  refine lt_of_le_of_lt ?_ hint.lintegral_lt_top
  rw [eJ_eq hS]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  rw [mLim_ofReal_of_ne_top S h, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := dI_le hu x
  have h2 := dI_nonneg S x
  have h3 : dI S x ^ 2 ≤ (x - u) ^ 2 := by
    rw [← sq_abs (x - u)]; exact pow_le_pow_left₀ h2 h1 2
  have h4 : c ≤ lam.toReal := min_le_left _ _
  have h5 : c ≤ 1 := min_le_right _ _
  have h6 : 0 ≤ (lam.toReal - c) * dI S x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h7 : 0 ≤ (1 - c) * ((x - u) ^ 2 - dI S x ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-! ### Lower bounds -/

/-- Every point of `I` is the end of an interval of length `δ` in `I`. -/
theorem _root_.AKMW.IsStripInterval.exists_length (hS : IsStripInterval S) :
    ∃ δ > 0, ∀ u ∈ S, Icc (u - δ) u ⊆ S ∨ Icc u (u + δ) ⊆ S := by
  obtain ⟨m, hm⟩ := hS.interior
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior m hm
  have hsub : ∀ v, |v - m| < r → v ∈ S := fun v hv ↦
    interior_subset (hb (by simpa [Real.dist_eq] using hv))
  refine ⟨r / 2, by positivity, fun u hu ↦ ?_⟩
  rcases le_total u m with h | h
  · right
    refine (Icc_subset_Icc_right (by linarith : u + r / 2 ≤ m + r / 2)).trans
      (hS.ordConnected.out hu (hsub _ ?_))
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
  · left
    refine (Icc_subset_Icc_left (by linarith : m - r / 2 ≤ u - r / 2)).trans
      (hS.ordConnected.out (hsub _ ?_) hu)
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith

/-- `J_λ(t) ≥ c e^{t²/2}` on `2I`. -/
theorem exists_le_eJ (hS : IsStripInterval S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ≥0∞), ∀ u ∈ S,
      ENNReal.ofReal (c * Real.exp ((2 * u) ^ 2 / 2)) ≤ eJ S lam (2 * u) := by
  obtain ⟨δ, hδ, h⟩ := hS.exists_length
  refine ⟨Real.exp (-2 * δ ^ 2) * δ, by positivity, fun lam u hu ↦ ?_⟩
  refine le_trans ?_ (eJ_top_le hS.measurableSet lam _)
  have key : ∀ A : Set ℝ, MeasurableSet A → A ⊆ S → volume A = ENNReal.ofReal δ →
      (∀ x ∈ A, |x - u| ≤ δ) →
      ENNReal.ofReal (Real.exp (-2 * δ ^ 2) * δ * Real.exp ((2 * u) ^ 2 / 2)) ≤
        eJ S ⊤ (2 * u) := by
    intro A hA hAS hvol hd
    simp only [eJ, ite_true]
    refine le_trans ?_ (lintegral_mono_set hAS)
    refine le_trans ?_ (setLIntegral_mono' hA (f := fun _ ↦
      ENNReal.ofReal (Real.exp (-2 * δ ^ 2) * Real.exp ((2 * u) ^ 2 / 2))) fun x hx ↦ ?_)
    · rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_right_comm])
    · rw [← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : (x - u) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd x hx) 2
      nlinarith
  rcases h u hu with h | h
  · refine key _ measurableSet_Icc h (by simp) fun x hx ↦ ?_
    rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
  · refine key _ measurableSet_Icc h (by simp) fun x hx ↦ ?_
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]

theorem eJ_pos_of_mem (hS : IsStripInterval S) (lam : ℝ≥0∞) {u : ℝ} (hu : u ∈ S) :
    0 < eJ S lam (2 * u) := by
  obtain ⟨c, hc, h⟩ := exists_le_eJ hS
  exact lt_of_lt_of_le (by positivity) (h lam u hu)

theorem half_mem (ht : t ∈ freq S) : t / 2 ∈ S := interior_subset (mem_freq.1 ht)

theorem eJ_pos (hS : IsStripInterval S) (lam : ℝ≥0∞) (ht : t ∈ freq S) : 0 < eJ S lam t := by
  simpa [mul_div_cancel₀] using eJ_pos_of_mem hS lam (half_mem ht)

theorem J_pos (hS : IsStripInterval S) (lam : ℝ≥0∞) (ht : t ∈ freq S) : 0 < J S lam t :=
  ENNReal.toReal_pos (eJ_pos hS lam ht).ne' (eJ_lt_top hS.measurableSet lam ht).ne

theorem ofReal_J (hS : IsStripInterval S) (lam : ℝ≥0∞) (ht : t ∈ freq S) :
    ENNReal.ofReal (J S lam t) = eJ S lam t :=
  ENNReal.ofReal_toReal (eJ_lt_top hS.measurableSet lam ht).ne

/-- The lower bound in N41 (1247-1248). -/
theorem exists_le_J (hS : IsStripInterval S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ≥0∞), ∀ t ∈ freq S, c * Real.exp (t ^ 2 / 2) ≤ J S lam t := by
  obtain ⟨c, hc, h⟩ := exists_le_eJ hS
  refine ⟨c, hc, fun lam t ht ↦ ?_⟩
  have h1 := h lam _ (half_mem ht)
  rw [mul_div_cancel₀ _ two_ne_zero, ← ofReal_J hS lam ht] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1

end AKMW.Fourier

end
