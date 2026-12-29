module

public import AKMW.Lib.Fourier.PartialFourier
public import AKMW.Lib.Fourier.L2Fourier
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Paley-Wiener identification (1287-1335)

An entire `f` with the growth (1099-1103) and `∫ |f|² m_λ dA ≤ 1` is `B b` with `‖b‖_λ ≤ 1`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {f : ℂ → ℂ} {C A : ℝ} {b : ℝ → ℂ}

/-- The left half of (1269-1277), for any `f`. -/
theorem lintegral_eq_lines (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Continuous f) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 := by
  have hm := measurable_mLim hS lam
  have hfm := hf.measurable
  rw [area, lintegral_smul_measure, smul_eq_mul, lintegral_complex (by fun_prop)]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  have h0 := mLim_nonneg S lam x
  rw [gfun, eNorm_mul, mul_pow, ← ofReal_norm, ← ofReal_norm (exp _), norm_exp_sq_half,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mLim_add_mul_I, mul_comm]
  congr 2
  rw [← Real.exp_natCast_mul, mul_right_comm, ← Real.exp_add]
  congr 2
  push_cast; ring

/-- The estimate (1316-1326) at one abscissa `x`: if `|x - c| ≤ d_I(x)` and `α x ≤ t x` on
the support of `η`, the pairing of `g(x + i·)` with the transform of `e^{-xt} η(t)` is at most
`K (2 + |x|)^n e^{(2c - α) x}`, with `K` and `n` independent of `x`, `c`, `α`. The vanishing of the
spectrum off `2I` is in `exists_spectrum`. -/
theorem exists_pairing_le (S : Set ℝ)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) {η : ℝ → ℂ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ (K : ℝ) (n : ℕ), ∀ x c α : ℝ, |x - c| ≤ dI S x → (∀ t ∈ tsupport η, -(x * t) ≤ -(x * α)) →
      ‖∫ y : ℝ, gfun f (x + y * I) * laplaceU η (y * I + x)‖ ≤
        K * ((2 + |x|) ^ n * Real.exp ((2 * c - α) * x)) := by
  obtain ⟨K, n, hK, hg⟩ := exists_norm_gfun_le S h
  obtain ⟨D, hD, hH⟩ := exists_norm_laplaceU_le (n + 2) hη hc
  refine ⟨K * D * ∫ y : ℝ, ((1 + |y|) ^ 2)⁻¹, n, fun x c α hd hsupp ↦ ?_⟩
  have key (y : ℝ) : ‖gfun f (x + y * I) * laplaceU η (y * I + x)‖ ≤
      K * D * ((2 + |x|) ^ n * Real.exp ((2 * c - α) * x)) * ((1 + |y|) ^ 2)⁻¹ := by
    have h1 := hH (y * I + x) (-(x * α)) fun t ht ↦ by simpa using hsupp t ht
    have e1 : (y * I + x : ℂ).im = y := by simp
    rw [e1] at h1
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
    have h2 : Real.exp (x ^ 2 - dI S x ^ 2) * Real.exp (-(x * α)) ≤
        Real.exp ((2 * c - α) * x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (x - c) ^ 2 ≤ dI S x ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      nlinarith [sq_nonneg c]
    calc ‖gfun f (x + y * I)‖ * ‖laplaceU η (y * I + x)‖ * (1 + |y|) ^ 2
        ≤ (K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) * (1 + |y|) ^ n) *
          ‖laplaceU η (y * I + x)‖ * (1 + |y|) ^ 2 := by gcongr; exact hg x y
      _ = K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) *
          ((1 + |y|) ^ (n + 2) * ‖laplaceU η (y * I + x)‖) := by ring
      _ ≤ K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) *
          (D * Real.exp (-(x * α))) := by gcongr
      _ = K * D * ((2 + |x|) ^ n * (Real.exp (x ^ 2 - dI S x ^ 2) * Real.exp (-(x * α)))) := by
          ring
      _ ≤ _ := by gcongr
  refine (norm_integral_le_of_norm_le (integrable_one_add_abs.const_mul _)
    (ae_of_all _ key)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

theorem tendsto_bound_atTop (n : ℕ) {κ : ℝ} (hκ : κ < 0) :
    Tendsto (fun x : ℝ ↦ (2 + |x|) ^ n * Real.exp (κ * x)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_atTop_add_const_left atTop 2 (tendsto_id (α := ℝ)) |>.const_mul_atTop
      (neg_pos.2 hκ))
  have h2 := h1.const_mul ((-κ)⁻¹ ^ n * Real.exp (-κ * 2))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp only [Function.comp_apply, id, abs_of_nonneg hx, mul_pow]
  rw [show κ * x = -κ * 2 + -(-κ * (2 + x)) by ring, Real.exp_add]
  have : (-κ)⁻¹ ^ n * (-κ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (neg_pos.2 hκ).ne', one_pow]
  linear_combination (2 + x) ^ n * Real.exp (-κ * 2) * Real.exp (-(-κ * (2 + x))) * this

theorem tendsto_bound_atBot (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦ (2 + |x|) ^ n * Real.exp (κ * x)) atBot (𝓝 0) := by
  refine ((tendsto_bound_atTop n (neg_neg_of_pos hκ)).comp tendsto_neg_atBot_atTop).congr
    fun x ↦ ?_
  simp

/-- Almost every `t ∉ 2I°` lies beyond an endpoint of `2I`: `t / 2` is larger than all points of
`I`, or smaller than all of them. -/
theorem ae_notMem_freq (hS : IsStripInterval S) :
    ∀ᵐ t : ℝ, t ∉ freq S → (∀ s ∈ S, s < t / 2) ∨ ∀ s ∈ S, t / 2 < s := by
  have hconv : Convex ℝ S := hS.ordConnected.convex
  have h0 : volume (frontier S) = 0 := hconv.addHaar_frontier volume
  have h1 : volume ((fun t : ℝ ↦ (2 : ℝ)⁻¹ * t) ⁻¹' frontier S) = 0 := by
    rw [Real.volume_preimage_mul_left (by norm_num), h0, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with t ht hf
  have ht2 : t / 2 ∉ S := fun h2 ↦ ht <| by
    rw [mem_preimage, inv_mul_eq_div, hS.closed.frontier_eq]
    exact ⟨h2, fun h3 ↦ hf (mem_freq.2 h3)⟩
  by_contra! hcon
  obtain ⟨⟨s, hs, hs'⟩, s', hs1, hs1'⟩ := hcon
  exact ht2 (hS.ordConnected.out hs1 hs ⟨hs1', hs'⟩)

theorem contDiff_cexp_mul (c : ℂ) : ContDiff ℝ ∞ fun t : ℝ ↦ exp (c * (t : ℂ)) :=
  (contDiff_const.mul ofRealCLM.contDiff).cexp

/-- The spectrum: `b` with `ĝ(x, t) = e^{tx} b(t)` as in (1296). -/
theorem exists_spectrum (hS : IsStripInterval S) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) {x₀ : ℝ}
    (hx₀ : ∫⁻ y : ℝ, ‖gfun f (x₀ + y * I)‖ₑ ^ 2 < ⊤) :
    ∃ b : ℝ → ℂ, Measurable b ∧ LocallyIntegrable b ∧
      (∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → ∀ x : ℝ,
        ∫ y : ℝ, gfun f (x + y * I) * laplaceU η (y * I) = ∫ t : ℝ, b t * (exp (x * t) * η t)) ∧
      ∀ᵐ t : ℝ, t ∉ freq S → b t = 0 := by
  have hgc := (differentiable_gfun hf).continuous
  have hL (x : ℝ) (hx : ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 < ⊤) :
      MemLp (fun y : ℝ ↦ gfun f (x + y * I)) 2 := by
    exact (memLp_two_iff
      (by fun_prop : Continuous fun y : ℝ ↦ gfun f (x + y * I)).aestronglyMeasurable).2 hx
  obtain ⟨β, hβm, hβn, hβ, -⟩ := exists_l2_fourier (hL x₀ hx₀)
  have hβ2 : MemLp β 2 := by
    rwa [memLp_two_iff hβm.aestronglyMeasurable, hβn]
  set b : ℝ → ℂ := fun t ↦ exp (-x₀ * t) * β t with hb
  have hbl : LocallyIntegrable b := by
    have h1 : LocallyIntegrable β := hβ2.locallyIntegrable one_le_two
    exact h1.continuous_mul (g := fun t : ℝ ↦ exp (-x₀ * t)) (by fun_prop)
  have hpair (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : ℝ) :
      ∫ y : ℝ, gfun f (x + y * I) * laplaceU η (y * I) = ∫ t : ℝ, b t * (exp (x * t) * η t) := by
    rw [partial_fourier_shift S hf h hη hc x x₀]
    simp only [← laplaceU_exp_mul]
    rw [hβ _ ((contDiff_cexp_mul (x - x₀ : ℝ)).mul hη)
      hc.mul_left]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [hb]
    rw [show exp ((x - x₀ : ℝ) * (t : ℂ)) = exp (-x₀ * t) * exp (x * t) by
      rw [← exp_add]; congr 1; push_cast; ring]
    ring
  -- a test function supported beyond an endpoint
  have hzero (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : ℝ) :
      ∫ t, b t * η t = ∫ y : ℝ, gfun f (x + y * I) * laplaceU η (y * I + x) := by
    have h1 := hpair (fun t ↦ exp ((-x : ℝ) * (t : ℂ)) * η t)
      ((contDiff_cexp_mul (-x : ℝ)).mul hη) hc.mul_left x
    simp only [laplaceU_exp_mul, ofReal_neg, sub_neg_eq_add] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only
    rw [← mul_assoc (exp _), ← exp_add]
    simp
  have hright : ∀ᵐ t : ℝ, (∀ s ∈ S, s < t / 2) → b t = 0 := by
    by_cases hbdd : BddAbove S
    · have hne : S.Nonempty := hS.interior.mono interior_subset
      have hmem : sSup S ∈ S := hS.closed.csSup_mem hne hbdd
      have := (isOpen_Ioi (a := 2 * sSup S)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (μ := volume) (hbl.locallyIntegrableOn _) fun g hg hgc hgs ↦ ?_
      · filter_upwards [this] with t ht h2
        refine ht ?_
        have := h2 _ hmem
        rw [mem_Ioi]; linarith
      · set η : ℝ → ℂ := fun t ↦ (g t : ℂ) with hηdef
        have hη : ContDiff ℝ ∞ η := ofRealCLM.contDiff.comp hg
        have hηc : HasCompactSupport η := hgc.comp_left ofReal_zero
        have hηs : tsupport η ⊆ tsupport g := closure_mono fun t ht h0 ↦ ht (by simp [hηdef, h0])
        have e1 : ∫ t, g t • b t = ∫ t, b t * η t :=
          integral_congr_ae (ae_of_all _ fun t ↦ by simp [hηdef, mul_comm])
        rw [e1]
        obtain ⟨α, hα, hα'⟩ : ∃ α, 2 * sSup S < α ∧ ∀ t ∈ tsupport η, α ≤ t := by
          rcases (tsupport η).eq_empty_or_nonempty with he | hn
          · exact ⟨2 * sSup S + 1, by linarith, by simp [he]⟩
          · obtain ⟨α, h1, h2⟩ := hηc.isCompact.exists_isLeast hn
            exact ⟨α, hgs (hηs h1), h2⟩
        obtain ⟨K, n, hK⟩ := exists_pairing_le S h hη hηc
        have hlim := (tendsto_bound_atTop n (sub_neg.2 hα)).const_mul K
        rw [mul_zero] at hlim
        refine tendsto_nhds_unique tendsto_const_nhds (squeeze_zero_norm' ?_ hlim)
        filter_upwards [eventually_ge_atTop (max 0 (sSup S))] with x hx
        rw [hzero η hη hηc x]
        refine hK x (sSup S) α ?_ fun t ht ↦ ?_
        · rw [abs_of_nonneg (sub_nonneg.2 ((le_max_right _ _).trans hx)), dI]
          refine (le_infDist hne).2 fun s hs ↦ ?_
          rw [Real.dist_eq]
          have := le_csSup hbdd hs
          exact (by linarith : x - sSup S ≤ x - s).trans (le_abs_self _)
        · have := hα' t ht
          have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
          nlinarith
    · refine ae_of_all _ fun t ht ↦ (hbdd ⟨t / 2, fun s hs ↦ (ht s hs).le⟩).elim
  have hleft : ∀ᵐ t : ℝ, (∀ s ∈ S, t / 2 < s) → b t = 0 := by
    by_cases hbdd : BddBelow S
    · have hne : S.Nonempty := hS.interior.mono interior_subset
      have hmem : sInf S ∈ S := hS.closed.csInf_mem hne hbdd
      have := (isOpen_Iio (a := 2 * sInf S)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (μ := volume) (hbl.locallyIntegrableOn _) fun g hg hgc hgs ↦ ?_
      · filter_upwards [this] with t ht h2
        refine ht ?_
        have := h2 _ hmem
        rw [mem_Iio]; linarith
      · set η : ℝ → ℂ := fun t ↦ (g t : ℂ) with hηdef
        have hη : ContDiff ℝ ∞ η := ofRealCLM.contDiff.comp hg
        have hηc : HasCompactSupport η := hgc.comp_left ofReal_zero
        have hηs : tsupport η ⊆ tsupport g := closure_mono fun t ht h0 ↦ ht (by simp [hηdef, h0])
        have e1 : ∫ t, g t • b t = ∫ t, b t * η t :=
          integral_congr_ae (ae_of_all _ fun t ↦ by simp [hηdef, mul_comm])
        rw [e1]
        obtain ⟨α, hα, hα'⟩ : ∃ α, α < 2 * sInf S ∧ ∀ t ∈ tsupport η, t ≤ α := by
          rcases (tsupport η).eq_empty_or_nonempty with he | hn
          · exact ⟨2 * sInf S - 1, by linarith, by simp [he]⟩
          · obtain ⟨α, h1, h2⟩ := hηc.isCompact.exists_isGreatest hn
            exact ⟨α, hgs (hηs h1), h2⟩
        obtain ⟨K, n, hK⟩ := exists_pairing_le S h hη hηc
        have hlim := (tendsto_bound_atBot n (sub_pos.2 hα)).const_mul K
        rw [mul_zero] at hlim
        refine tendsto_nhds_unique tendsto_const_nhds (squeeze_zero_norm' ?_ hlim)
        filter_upwards [eventually_le_atBot (min 0 (sInf S))] with x hx
        rw [hzero η hη hηc x]
        refine hK x (sInf S) α ?_ fun t ht ↦ ?_
        · rw [abs_of_nonpos (sub_nonpos.2 (hx.trans (min_le_right _ _))), dI]
          refine (le_infDist hne).2 fun s hs ↦ ?_
          rw [Real.dist_eq]
          have := csInf_le hbdd hs
          exact (by linarith : -(x - sInf S) ≤ -(x - s)).trans (neg_le_abs _)
        · have := hα' t ht
          have hx0 : x ≤ 0 := hx.trans (min_le_left _ _)
          nlinarith
    · refine ae_of_all _ fun t ht ↦ (hbdd ⟨t / 2, fun s hs ↦ (ht s hs).le⟩).elim
  refine ⟨b, by fun_prop, hbl, hpair, ?_⟩
  filter_upwards [ae_notMem_freq hS, hright, hleft] with t h1 h2 h3 h4
  exact (h1 h4).elim h2 h3

/-- L4, second assertion. -/
theorem exists_transform_eq (hS : IsStripInterval S) (lam : ℝ≥0∞) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b ≤ 1 ∧ f = transform S b := by
  have hSm := hS.measurableSet
  have hgc := (differentiable_gfun hf).continuous
  have hE := (isOpen_freq S).measurableSet
  -- the norm on the strip
  have hstrip : ∫⁻ x in S, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
      ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 ≤ ENNReal.ofReal Real.pi := by
    rw [lintegral_eq_lines hSm lam hf.continuous] at hL2
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have := mul_le_mul_right hL2 (ENNReal.ofReal Real.pi)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne',
      ENNReal.ofReal_one, one_mul, mul_one] at this
  have hNm : Measurable fun x : ℝ ↦ ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 := by
    have hj : Measurable fun p : ℝ × ℝ ↦ ‖gfun f (p.1 + p.2 * I)‖ₑ ^ 2 :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ gfun f (p.1 + p.2 * I)).measurable.eNorm.pow_const 2
    exact hj.lintegral_prod_right'
  have hmm : Measurable fun x : ℝ ↦ mLim S lam (x : ℂ) :=
    (measurable_mLim hSm lam).comp measurable_ofReal
  have hfin : ∀ᵐ x : ℝ ∂volume.restrict S, ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 < ⊤ := by
    filter_upwards [ae_lt_top (by fun_prop) (hstrip.trans_lt ENNReal.ofReal_lt_top).ne,
      ae_restrict_mem hSm] with x hx hxS
    refine ((ENNReal.mul_lt_top_iff.1 hx).elim (·.2) fun h' ↦ h'.elim (fun h0 ↦ ?_)
      fun h0 ↦ h0 ▸ ENNReal.zero_lt_top)
    rw [ENNReal.ofReal_eq_zero, mLim_ofReal_of_mem lam hxS] at h0
    exact absurd h0 (not_le.2 (by positivity))
  have hvol : volume.restrict S ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    intro h0
    have := (isOpen_interior.measure_pos volume hS.interior).trans_le (measure_mono interior_subset)
    exact this.ne' h0
  have : NeBot (ae (volume.restrict S)) := ae_neBot.2 hvol
  obtain ⟨x₀, hx₀⟩ := hfin.exists
  obtain ⟨b, hbm, hbl, hpair, hb0⟩ := exists_spectrum hS hf h hx₀
  -- on almost every line in the strip the `L²` transform is `e^{tx} b(t)`
  have hline (x : ℝ) (hx : ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 < ⊤) :
      ∫⁻ t, ‖slice S b x t‖ₑ ^ 2 = ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 ∧
      (Integrable (slice S b x) → ∀ᵐ y : ℝ, gfun f (x + y * I) =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, exp (t * (y * I)) * slice S b x t) := by
    have hL : MemLp (fun y : ℝ ↦ gfun f (x + y * I)) 2 := by
      exact (memLp_two_iff
        (by fun_prop : Continuous fun y : ℝ ↦ gfun f (x + y * I)).aestronglyMeasurable).2 hx
    obtain ⟨β, hβm, hβn, hβ, hβi⟩ := exists_l2_fourier hL
    have hβ2 : MemLp β 2 := by
      rwa [memLp_two_iff hβm.aestronglyMeasurable, hβn]
    have h1 : ∀ᵐ t : ℝ, β t = exp (x * t) * b t := by
      refine ae_eq_of_integral_contDiff_smul_eq (hβ2.locallyIntegrable one_le_two)
        (hbl.continuous_mul (g := fun t : ℝ ↦ exp (x * t)) (by fun_prop)) fun g hg hgc ↦ ?_
      have := (hβ (fun t ↦ (g t : ℂ)) (ofRealCLM.contDiff.comp hg)
        (hgc.comp_left ofReal_zero)).symm.trans
          (hpair (fun t ↦ (g t : ℂ)) (ofRealCLM.contDiff.comp hg) (hgc.comp_left ofReal_zero) x)
      refine Eq.trans ?_ (this.trans ?_) <;>
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_) <;> simp only [real_smul] <;> ring
    have h2 : β =ᵐ[volume] slice S b x := by
      filter_upwards [h1, hb0] with t ht ht'
      by_cases hm : t ∈ freq S
      · rw [ht, slice, indicator_of_mem hm, mul_comm (x : ℂ)]
      · rw [ht, slice, indicator_of_notMem hm, ht' hm, mul_zero]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rw [← hβn]
      exact lintegral_congr_ae (h2.mono fun t ht ↦ by simp only [ht])
    · filter_upwards [hβi (hi.congr h2.symm)] with y hy
      rw [hy]
      congr 1
      exact integral_congr_ae (h2.mono fun t ht ↦ by simp only [ht])
  -- the norm of `b` for `λ = ∞`
  have htop : bnormSq S ⊤ b < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hmt := measurable_mLim hSm ⊤
    have e1 : ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 * eJ S ⊤ t =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S ⊤ x) * ∫⁻ t, ‖slice S b x t‖ₑ ^ 2 := by
      have e2 (t : ℝ) : ‖b t‖ₑ ^ 2 * eJ S ⊤ t =
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S ⊤ x) * ‖b t‖ₑ ^ 2 := by
        rw [lintegral_mul_const _ (by fun_prop), eJ_eq hSm, mul_comm]
      simp only [e2]
      rw [← lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun x ↦ ?_
      have h0 := mLim_nonneg S ⊤ x
      rw [lintegral_slice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [sub_eq_neg_add, Real.exp_add]; ring
    rw [e1]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.pi))
    refine le_trans (le_of_eq ?_) hstrip
    rw [← lintegral_indicator hSm]
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hSm).1 hfin] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, (hline x (hx hxS)).1, mLim_ofReal_of_mem _ hxS,
        mLim_ofReal_of_mem _ hxS]
    · rw [indicator_of_notMem hxS, mLim_ofReal_top_of_notMem hxS]
      simp
  have hG := gaussSq_lt_top hS htop
  -- equality on one line, hence everywhere
  have hTd := differentiable_transform hbm hG
  have hae : ∀ᵐ y : ℝ, f (x₀ + y * I) = transform S b (x₀ + y * I) := by
    filter_upwards [(hline x₀ hx₀).2 (integrable_slice hbm hG x₀)] with y hy
    rw [transform_line, div_eq_mul_inv, mul_assoc, ← hy, gfun, ← mul_assoc, ← exp_add]
    rw [show -(x₀ + y * I : ℂ) ^ 2 / 2 + (x₀ + y * I : ℂ) ^ 2 / 2 = 0 by ring, exp_zero, one_mul]
  have hall : (fun y : ℝ ↦ f (x₀ + y * I)) = fun y : ℝ ↦ transform S b (x₀ + y * I) :=
    Measure.eq_of_ae_eq hae (hf.continuous.comp (by fun_prop))
      (hTd.continuous.comp (by fun_prop))
  have hEq : f = transform S b := by
    refine AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ) (z₀ := (x₀ : ℂ))
      (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hTd.analyticAt z) ?_
    have hu : Tendsto (fun n : ℕ ↦ (x₀ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
        (𝓝[≠] (x₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat
          (𝕜 := ℝ))
        have h2 := (h1.mul_const I).const_add (x₀ : ℂ)
        simpa [Function.comp_def] using h2
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, mul_eq_zero, I_ne_zero, or_false,
          ofReal_eq_zero]
        exact this.ne'
    exact hu.frequently (Frequently.of_forall fun n ↦ congrFun hall _)
  refine ⟨b, hbm, ?_, hEq⟩
  rw [← lintegral_transform hSm lam hbm hG, ← hEq]
  exact hL2

end AKMW.Fourier

end
