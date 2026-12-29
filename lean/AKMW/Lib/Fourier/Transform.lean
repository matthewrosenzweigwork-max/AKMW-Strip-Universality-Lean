module

public import AKMW.Lib.Fourier.Weight
public import AKMW.Lib.Fourier.Plancherel
public import AKMW.Defs.Transform
public import AKMW.Defs.BnormSq
public import AKMW.Defs.Area
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# The transform `B`

Absolute convergence, holomorphy, bounded evaluation, and the isometry (1247-1277).
The quantity `∫ |b|² e^{t²/2}` over `2I°` controls everything and is bounded by `‖b‖_λ²` for all `λ`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ → ℂ}

/-- Cauchy-Schwarz for `∫⁻`. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc _ ≤ _ := pow_le_pow_left₀ (zero_le) h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-- `∫ |b|² e^{t²/2}` over `2I°`. -/
@[expose] noncomputable def gaussSq (S : Set ℝ) (b : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (t ^ 2 / 2))

theorem exists_gaussSq_le (hS : IsStripInterval S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ≥0∞) (b : ℝ → ℂ),
      gaussSq S b ≤ ENNReal.ofReal C * bnormSq S lam b := by
  obtain ⟨c, hc, h⟩ := exists_le_J hS
  refine ⟨Real.pi / c, by positivity, fun lam b ↦ ?_⟩
  rw [bnormSq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show Real.pi / c * Real.pi⁻¹ = c⁻¹ by field_simp, gaussSq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (isOpen_freq S).measurableSet fun t ht ↦ ?_
  rw [mul_left_comm, ← ofReal_J hS lam ht, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [le_inv_mul_iff₀ hc]
  exact h lam t ht

theorem gaussSq_lt_top (hS : IsStripInterval S) (hfin : bnormSq S lam b < ⊤) :
    gaussSq S b < ⊤ := by
  obtain ⟨C, -, h⟩ := exists_gaussSq_le hS
  exact (h lam b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- `∫ e^{-t²/2} dt`. -/
@[expose] noncomputable def gaussMass : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(1 / 2) * t ^ 2))

theorem gaussMass_lt_top : gaussMass < ⊤ :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).lintegral_lt_top

theorem lintegral_exp_mul_sq_le (S : Set ℝ) (hb : Measurable b) (a : ℝ) :
    (∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * a)) * ‖b t‖ₑ) ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * a ^ 2)) * gaussMass * gaussSq S b := by
  have h := lintegral_mul_sq_le (volume.restrict (freq S))
    (f := fun t ↦ ENNReal.ofReal (Real.exp (t * a - t ^ 2 / 4)))
    (g := fun t ↦ ENNReal.ofReal (Real.exp (t ^ 2 / 4)) * ‖b t‖ₑ)
    (by fun_prop) (by fun_prop)
  calc _ = _ := by
        congr 1
        refine lintegral_congr fun t ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]
    _ ≤ _ := h
    _ ≤ _ := by
        refine mul_le_mul' ?_ (le_of_eq ?_)
        · refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
          rw [gaussMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal (Real.exp (2 * a ^ 2)) *
              ENNReal.ofReal (Real.exp (-(1 / 2) * t ^ 2))) (2 * a)]
          refine lintegral_congr fun t ↦ ?_
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← Real.exp_natCast_mul]
          congr 2; push_cast; ring
        · refine lintegral_congr fun t ↦ ?_
          rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm]
          congr 3; push_cast; ring

theorem enorm_exp_mul (t : ℝ) (z : ℂ) : ‖exp (t * z)‖ₑ = ENNReal.ofReal (Real.exp (t * z.re)) := by
  rw [← ofReal_norm, norm_exp]
  simp

theorem lintegral_exp_mul_lt_top (S : Set ℝ) (hb : Measurable b) (h : gaussSq S b < ⊤) (a : ℝ) :
    ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * a)) * ‖b t‖ₑ < ⊤ := by
  have h1 := (lintegral_exp_mul_sq_le S hb a).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top gaussMass_lt_top) h)
  exact (ENNReal.pow_lt_top_iff.1 h1).resolve_right two_ne_zero

theorem integrableOn_exp_mul (hb : Measurable b) (h : gaussSq S b < ⊤) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ exp (t * z) * b t) (freq S) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [eNorm_mul, enorm_exp_mul]
  exact lintegral_exp_mul_lt_top S hb h z.re

theorem differentiable_integral_exp_mul (hb : Measurable b) (h : gaussSq S b < ⊤) :
    Differentiable ℂ fun z ↦ ∫ t in freq S, exp (t * z) * b t := by
  intro z₀
  have hU : IsOpen {z : ℂ | |z.re - z₀.re| < 1} := isOpen_lt (by fun_prop) continuous_const
  have key : ∀ a : ℝ, IntegrableOn (fun t : ℝ ↦ Real.exp (t * a) * ‖b t‖) (freq S) := fun a ↦ by
    refine (integrableOn_exp_mul hb h (a : ℂ)).norm.congr (ae_of_all _ fun t ↦ ?_)
    simp [norm_exp]
  refine (TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn
    (F := fun z (t : ℝ) ↦ exp (t * z) * b t) (bound := fun t ↦
      Real.exp (t * (z₀.re + 1)) * ‖b t‖ + Real.exp (t * (z₀.re - 1)) * ‖b t‖)
    hU (by simp) (fun z _ ↦ (integrableOn_exp_mul hb h z).aestronglyMeasurable)
    (ae_of_all _ fun t z hz ↦ ?_) ((key _).add (key _))
    (ae_of_all _ fun t ↦ by fun_prop)).differentiableAt
  have hz' : |z.re - z₀.re| < 1 := hz
  rw [abs_lt] at hz'
  rw [norm_mul, norm_exp, ← add_mul]
  gcongr
  have : ((t : ℂ) * z).re = t * z.re := by simp
  rw [this]
  rcases le_total 0 t with ht | ht
  · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem differentiable_transform (hb : Measurable b) (h : gaussSq S b < ⊤) :
    Differentiable ℂ (transform S b) := by
  have := differentiable_integral_exp_mul hb h
  unfold transform
  fun_prop

/-- Bounded evaluation, with an explicit bound. -/
theorem enorm_transform_sq_le (S : Set ℝ) (hb : Measurable b) (z : ℂ) :
    ‖transform S b z‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (4 * ‖z‖ ^ 2)) * gaussMass * gaussSq S b := by
  have h1 : ‖exp (-z ^ 2 / 2) / (Real.sqrt (2 * Real.pi) : ℂ)‖ₑ ≤
      ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / 2)) := by
    rw [← ofReal_norm, norm_div, norm_exp]
    refine ENNReal.ofReal_le_ofReal ((div_le_self (Real.exp_pos _).le ?_).trans ?_)
    · rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]
      linarith [Real.two_le_pi]
    · refine Real.exp_le_exp.2 ((re_le_norm _).trans (le_of_eq ?_))
      simp
  have h2 : ‖∫ t in freq S, exp (t * z) * b t‖ₑ ≤
      ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * z.re)) * ‖b t‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp only [eNorm_mul, enorm_exp_mul]
  calc ‖transform S b z‖ₑ ^ 2 ≤ (ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / 2)) *
        ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * z.re)) * ‖b t‖ₑ) ^ 2 := by
        rw [transform, eNorm_mul]
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / 2)) ^ 2 *
        (ENNReal.ofReal (Real.exp (2 * z.re ^ 2)) * gaussMass * gaussSq S b) := by
        rw [mul_pow]
        gcongr
        exact lintegral_exp_mul_sq_le S hb z.re
    _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add]
        gcongr
        have h3 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm z) 2
        push_cast
        nlinarith [sq_nonneg ‖z‖]

/-- N41 (1249-1251): evaluation is bounded, uniformly on compact sets. -/
theorem exists_evaluation_bound (hS : IsStripInterval S) (lam : ℝ≥0∞) {K : Set ℂ}
    (hK : IsCompact K) : ∃ C : ℝ, ∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ →
      ∀ z ∈ K, ‖transform S b z‖ ^ 2 ≤ C * (bnormSq S lam b).toReal := by
  obtain ⟨C₀, -, hC₀⟩ := exists_gaussSq_le hS
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set M : ℝ≥0∞ := ENNReal.ofReal (Real.exp (4 * R ^ 2)) * gaussMass * ENNReal.ofReal C₀ with hM
  have hMt : M < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top gaussMass_lt_top)
    ENNReal.ofReal_lt_top
  refine ⟨M.toReal, fun b hb hfin z hz ↦ ?_⟩
  have h1 : ‖transform S b z‖ₑ ^ 2 ≤ M * bnormSq S lam b := by
    refine (enorm_transform_sq_le S hb z).trans ?_
    rw [hM, mul_assoc _ (ENNReal.ofReal C₀)]
    have h2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR z hz) 2
    gcongr
    exact hC₀ lam b
  rw [← ENNReal.toReal_mul]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_lt_top hMt hfin).ne h1
  simpa using h3

/-! ### The isometry -/

/-- `t ↦ e^{tx} b(t)`, extended by zero off `2I°`. -/
@[expose] noncomputable def slice (S : Set ℝ) (b : ℝ → ℂ) (x : ℝ) : ℝ → ℂ :=
  (freq S).indicator fun t ↦ exp (t * (x : ℂ)) * b t

theorem integrable_slice (hb : Measurable b) (h : gaussSq S b < ⊤) (x : ℝ) :
    Integrable (slice S b x) :=
  (integrable_indicator_iff (isOpen_freq S).measurableSet).2 (integrableOn_exp_mul hb h x)

theorem lintegral_slice (S : Set ℝ) (b : ℝ → ℂ) (x : ℝ) :
    ∫⁻ t, ‖slice S b x t‖ₑ ^ 2 =
      ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (2 * t * x)) * ‖b t‖ₑ ^ 2 := by
  rw [← lintegral_indicator (isOpen_freq S).measurableSet]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ freq S
  · rw [slice, indicator_of_mem ht, indicator_of_mem ht, eNorm_mul, enorm_exp_mul, mul_pow,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 3
    simp; ring
  · rw [slice, indicator_of_notMem ht, indicator_of_notMem ht]
    simp

theorem memLp_slice (hb : Measurable b) (h : gaussSq S b < ⊤) (x : ℝ) :
    MemLp (slice S b x) 2 := by
  refine (memLp_two_iff (integrable_slice hb h x).aestronglyMeasurable).2 ?_
  rw [lintegral_slice]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := Real.exp (2 * x ^ 2))) h)
  rw [gaussSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  rw [mul_left_comm, mul_comm (ENNReal.ofReal (Real.exp (2 * t * x))),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  gcongr
  nlinarith [sq_nonneg (t - 2 * x)]

theorem transform_line (S : Set ℝ) (b : ℝ → ℂ) (x y : ℝ) :
    transform S b (x + y * I) = exp (-(x + y * I) ^ 2 / 2) / (Real.sqrt (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, exp (t * (y * I)) * slice S b x t := by
  rw [transform, ← integral_indicator (isOpen_freq S).measurableSet]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ freq S
  · simp only [slice, indicator_of_mem ht]
    rw [← mul_assoc, ← exp_add]
    congr 2; ring
  · simp [slice, indicator_of_notMem ht]

theorem enorm_transform_line_sq (S : Set ℝ) (b : ℝ → ℂ) (x y : ℝ) :
    ‖transform S b (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (y ^ 2 - x ^ 2) * (2 * Real.pi)⁻¹) *
        ‖∫ t : ℝ, exp (t * (y * I)) * slice S b x t‖ₑ ^ 2 := by
  rw [transform_line, eNorm_mul, mul_pow]
  congr 1
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_div, norm_exp, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_natCast_mul, div_eq_mul_inv]
  congr 3
  have : (x + y * I : ℂ) ^ 2 = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) + (2 * x * y : ℝ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [show -(x + y * I : ℂ) ^ 2 / 2 = -((x + y * I : ℂ) ^ 2) / (2 : ℝ) by push_cast; ring, this,
    div_ofReal_re, neg_re, dI_ofReal_re]
  push_cast; ring

/-- The isometry (1269-1277), for every `b` with `∫ |b|² e^{t²/2} < ∞` and every `λ`; both sides
may be infinite. -/
theorem lintegral_transform (hS : MeasurableSet S) (lam : ℝ≥0∞) (hb : Measurable b)
    (h : gaussSq S b < ⊤) :
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area = bnormSq S lam b := by
  have hmeas := (differentiable_transform hb h).continuous.measurable
  have hm := measurable_mLim hS lam
  have hm' : Measurable fun x : ℝ ↦ mLim S lam (x : ℂ) := hm.comp measurable_ofReal
  rw [area, lintegral_smul_measure, smul_eq_mul, bnormSq, lintegral_complex (by fun_prop)]
  congr 1
  have h1 (x : ℝ) : ∫⁻ y : ℝ, ‖transform S b (x + y * I)‖ₑ ^ 2 *
        ENNReal.ofReal (mLim S lam (x + y * I)) =
      ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) * ‖b t‖ₑ ^ 2 := by
    have hc (y : ℝ) : ‖transform S b (x + y * I)‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam (x + y * I)) =
        ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x * (2 * Real.pi)⁻¹) *
          ‖∫ t : ℝ, exp (t * (y * I)) * slice S b x t‖ₑ ^ 2 := by
      rw [enorm_transform_line_sq, mLim_add_mul_I, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show y ^ 2 - x ^ 2 = -x ^ 2 + y ^ 2 by ring, Real.exp_add, Real.exp_neg (y ^ 2)]
      field_simp
    have h0 := mLim_nonneg S lam x
    simp only [hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_sq_line (integrable_slice hb h x) (memLp_slice hb h x), lintegral_slice, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [inv_mul_cancel_right₀ (by positivity), sub_eq_neg_add, Real.exp_add]
    ring
  simp only [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun t ↦ ?_
  rw [lintegral_mul_const _ (by fun_prop), eJ_eq hS, mul_comm]

end AKMW.Fourier

end
