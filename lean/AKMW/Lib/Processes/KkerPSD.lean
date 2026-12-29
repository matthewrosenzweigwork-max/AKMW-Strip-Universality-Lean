module

public import AKMW.Lib.Fourier.Weight
public import AKMW.Lib.Processes.Area
public import AKMW.Defs.Kker
public import TauCeti.Probability.Determinantal.Kernel.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The kernel `K_λ` is positive semidefinite and locally bounded

`K_λ(z, w) = ∫_{2I°} φ_t(z) conj (φ_t(w)) / (2 J_λ(t)) dt` with
`φ_t(z) = √(m_λ(z)) e^{-z²/2} e^{tz}`. Since `J_λ(t) ≥ c e^{t²/2}` on `2I°`, the integral
converges absolutely, locally uniformly.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace AKMW.Processes

open AKMW.Fourier

variable {S : Set ℝ}

/-- `φ_t(z) = √(m_λ(z)) e^{-z²/2} e^{tz}`. -/
def feature (S : Set ℝ) (lam : ℝ≥0∞) (t : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (mLim S lam z) : ℂ) * exp (-z ^ 2 / 2) * exp (t * z)

/-- `K_λ` as a superposition of kernels of rank one. -/
theorem Kker_eq_integral (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) :
    Kker S lam z w = ∫ t in freq S,
      (((2 * J S lam t)⁻¹ : ℝ) : ℂ) * (feature S lam t z * conj (feature S lam t w)) := by
  rw [Kker, Lker, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h1 : exp (-(z ^ 2 + conj w ^ 2) / 2) = exp (-z ^ 2 / 2) * exp (-conj w ^ 2 / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : exp (t * (z + conj w)) = exp (t * z) * exp (t * conj w) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : conj (feature S lam t w) = (Real.sqrt (mLim S lam w) : ℂ) *
      exp (-conj w ^ 2 / 2) * exp (t * conj w) := by
    simp only [feature, map_mul, ← Complex.exp_conj, map_div₀, map_neg, map_pow,
      Complex.conj_ofReal, map_ofNat]
  beta_reduce
  rw [h3, feature, h1, h2, Real.sqrt_mul (mLim_nonneg S lam z)]
  push_cast
  ring

/-- The size of `φ_t(z)`, up to `e^{t²/8}`. -/
def featureBound (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) : ℝ :=
  Real.sqrt (mLim S lam z) * Real.exp (5 * ‖z‖ ^ 2 / 2)

theorem norm_feature_le (S : Set ℝ) (lam : ℝ≥0∞) (t : ℝ) (z : ℂ) :
    ‖feature S lam t z‖ ≤ featureBound S lam z * Real.exp (t ^ 2 / 8) := by
  have h1 : (-z ^ 2 / 2 : ℂ).re ≤ ‖z‖ ^ 2 / 2 := by
    refine (re_le_norm _).trans ?_
    simp
  have h2 : (t * z : ℂ).re ≤ t ^ 2 / 8 + 2 * ‖z‖ ^ 2 := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|t| / 2 - 2 * ‖z‖), sq_abs t]
  rw [feature, featureBound, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
    Complex.norm_exp, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.sqrt_nonneg _)

theorem measurable_feature (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) :
    Measurable fun t : ℝ ↦ feature S lam t z := by
  unfold feature
  fun_prop

/-- The integrand of `Kker_eq_integral` is dominated by a Gaussian. -/
theorem exists_norm_integrand_le (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ freq S, ∀ z w : ℂ,
      ‖(((2 * J S lam t)⁻¹ : ℝ) : ℂ) * (feature S lam t z * conj (feature S lam t w))‖ ≤
        C * featureBound S lam z * featureBound S lam w * Real.exp (-(1 / 4) * t ^ 2) := by
  obtain ⟨c, hc, hJ⟩ := exists_le_J hS
  refine ⟨(2 * c)⁻¹, by positivity, fun t ht z w ↦ ?_⟩
  have h1 := hJ lam t ht
  have h0 : 0 < c * Real.exp (t ^ 2 / 2) := by positivity
  have h2 : (2 * J S lam t)⁻¹ ≤ (2 * c)⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    rw [Real.exp_neg, ← mul_inv, mul_assoc]
    exact inv_anti₀ (by positivity) (by linarith)
  have hJ0 : 0 ≤ (2 * J S lam t)⁻¹ := by
    have : 0 < J S lam t := h0.trans_le h1
    positivity
  have hb (z : ℂ) : 0 ≤ featureBound S lam z := by unfold featureBound; positivity
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hJ0]
  calc (2 * J S lam t)⁻¹ * (‖feature S lam t z‖ * ‖feature S lam t w‖)
      ≤ ((2 * c)⁻¹ * Real.exp (-(t ^ 2 / 2))) *
        ((featureBound S lam z * Real.exp (t ^ 2 / 8)) *
          (featureBound S lam w * Real.exp (t ^ 2 / 8))) := by
        have := norm_feature_le S lam t z
        have := norm_feature_le S lam t w
        have := hb z
        have := hb w
        gcongr
    _ = (2 * c)⁻¹ * featureBound S lam z * featureBound S lam w *
        (Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 8) * Real.exp (t ^ 2 / 8)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

theorem integrable_integrand (hS : IsStripInterval S) (lam : ℝ≥0∞) (z w : ℂ) :
    IntegrableOn (fun t : ℝ ↦
      (((2 * J S lam t)⁻¹ : ℝ) : ℂ) * (feature S lam t z * conj (feature S lam t w))) (freq S) := by
  obtain ⟨C, -, hC⟩ := exists_norm_integrand_le hS lam
  have hg : Integrable fun t : ℝ ↦ C * featureBound S lam z * featureBound S lam w *
      Real.exp (-(1 / 4) * t ^ 2) := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hg.integrableOn.mono' ?_ ?_
  · have h1 := measurable_feature S lam z
    have h2 := measurable_feature S lam w
    have h3 := measurable_J hS.measurableSet lam
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · exact (ae_restrict_iff' (isOpen_freq S).measurableSet).2 (ae_of_all _ fun t ht ↦ hC t ht z w)

theorem featureBound_nonneg (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) : 0 ≤ featureBound S lam z := by
  unfold featureBound; positivity

/-- A bound for `K_λ` by the product of a function of `z` and a function of `w`. -/
theorem exists_norm_Kker_le (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ,
      ‖Kker S lam z w‖ ≤ C * featureBound S lam z * featureBound S lam w := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_integrand_le hS lam
  have hg : Integrable fun t : ℝ ↦ Real.exp (-(1 / 4) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hI : 0 ≤ ∫ t : ℝ, Real.exp (-(1 / 4) * t ^ 2) := integral_nonneg fun t ↦ (Real.exp_pos _).le
  refine ⟨C * ∫ t : ℝ, Real.exp (-(1 / 4) * t ^ 2), by positivity, fun z w ↦ ?_⟩
  have hz := featureBound_nonneg S lam z
  have hw := featureBound_nonneg S lam w
  rw [Kker_eq_integral]
  calc _ ≤ ∫ t in freq S, C * featureBound S lam z * featureBound S lam w *
        Real.exp (-(1 / 4) * t ^ 2) :=
        norm_integral_le_of_norm_le (hg.const_mul _).integrableOn
          ((ae_restrict_iff' (isOpen_freq S).measurableSet).2 (ae_of_all _ fun t ht ↦ hC t ht z w))
    _ ≤ ∫ t : ℝ, C * featureBound S lam z * featureBound S lam w * Real.exp (-(1 / 4) * t ^ 2) :=
        setIntegral_le_integral (hg.const_mul _) (ae_of_all _ fun t ↦ by positivity)
    _ = _ := by rw [integral_const_mul]; ring

theorem exists_featureBound_le (hS : IsStripInterval S) (lam : ℝ≥0∞) (r : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ r → featureBound S lam z ≤ C := by
  obtain ⟨s₀, hs₀⟩ := hS.interior.mono interior_subset
  refine ⟨Real.sqrt (Real.exp (2 * (r + |s₀|) ^ 2)) * Real.exp (5 * r ^ 2 / 2), fun z hz ↦ ?_⟩
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hm : mLim S lam z ≤ Real.exp (2 * (r + |s₀|) ^ 2) := by
    by_cases h : lam = ⊤
    · subst h
      rw [mLim_top]
      refine indicator_le' (fun z _ ↦ Real.exp_le_exp.2 ?_) (fun z _ ↦ (Real.exp_pos _).le) z
      nlinarith [sq_nonneg ‖z‖, sq_nonneg (r + |s₀|)]
    · rw [mLim_of_ne_top S h]
      refine Real.exp_le_exp.2 ?_
      have h1 : dI S z.re ≤ r + |s₀| :=
        (dI_le hs₀ _).trans ((abs_sub _ _).trans (by linarith [Complex.abs_re_le_norm z]))
      have h2 : dI S z.re ^ 2 ≤ (r + |s₀|) ^ 2 := pow_le_pow_left₀ (dI_nonneg _ _) h1 2
      have h3 : 0 ≤ lam.toReal * dI S z.re ^ 2 := by positivity
      nlinarith [sq_nonneg ‖z‖]
  unfold featureBound
  gcongr

/-- `K_λ` is bounded on bounded sets. -/
theorem exists_norm_Kker_le_of_norm_le (hS : IsStripInterval S) (lam : ℝ≥0∞) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖Kker S lam z w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Kker_le hS lam
  obtain ⟨B, hB⟩ := exists_featureBound_le hS lam r
  refine ⟨C * |B| * |B|, by positivity, fun z w hz hw ↦ (hC z w).trans ?_⟩
  have h1 := (hB z hz).trans (le_abs_self B)
  have h2 := (hB w hw).trans (le_abs_self B)
  have := featureBound_nonneg S lam z
  have := featureBound_nonneg S lam w
  gcongr

/-- `K_λ` is Hermitian. -/
theorem conj_Kker (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) :
    conj (Kker S lam z w) = Kker S lam w z := by
  rw [Kker_eq_integral, Kker_eq_integral, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- `K_λ` is positive semidefinite. -/
theorem posSemidef_Kker (hS : IsStripInterval S) (lam : ℝ≥0∞) {ι : Type*} [Fintype ι]
    (x : ι → ℂ) : (Matrix.of fun i j ↦ Kker S lam (x i) (x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    exact conj_Kker S lam _ _
  · set F : ℝ → ℂ := fun t ↦ ∑ i, conj (v i) * feature S lam t (x i) with hF
    have hterm (i j : ι) : IntegrableOn (fun t : ℝ ↦ conj (v i) * v j *
        ((((2 * J S lam t)⁻¹ : ℝ) : ℂ) * (feature S lam t (x i) * conj (feature S lam t (x j)))))
        (freq S) := (integrable_integrand hS lam (x i) (x j)).const_mul _
    have h1 : star v ⬝ᵥ ((Matrix.of fun i j ↦ Kker S lam (x i) (x j)).mulVec v) =
        ∫ t in freq S, (((2 * J S lam t)⁻¹ * ‖F t‖ ^ 2 : ℝ) : ℂ) := by
      calc _ = ∑ i, ∑ j, ∫ t in freq S, conj (v i) * v j * ((((2 * J S lam t)⁻¹ : ℝ) : ℂ) *
            (feature S lam t (x i) * conj (feature S lam t (x j)))) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul, ← Kker_eq_integral, Pi.star_apply, Complex.star_def]
            ring
        _ = ∫ t in freq S, ∑ i, ∑ j, conj (v i) * v j * ((((2 * J S lam t)⁻¹ : ℝ) : ℂ) *
            (feature S lam t (x i) * conj (feature S lam t (x j)))) := by
            rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
            exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hterm i j).symm
        _ = _ := by
            refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            have h2 : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * conj (F t) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have h3 : F t * conj (F t) = ∑ i, ∑ j, (conj (v i) * feature S lam t (x i)) *
                (v j * conj (feature S lam t (x j))) := by
              simp only [hF, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
            beta_reduce
            rw [Complex.ofReal_mul, h2, h3, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    rw [h1, integral_complex_ofReal, Complex.zero_le_real]
    refine setIntegral_nonneg (isOpen_freq S).measurableSet fun t ht ↦ ?_
    have := J_pos hS lam ht
    positivity

/-- The kernel matrices of `K_λ` are positive semidefinite at every tuple. -/
theorem isAEPSDKernel_Kker (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    TauCeti.IsAEPSDKernel (Kker S lam) area :=
  TauCeti.isAEPSDKernel_iff.2 fun _ ↦ ae_of_all _ fun x ↦ posSemidef_Kker hS lam x

/-- The diagonal of `K_λ` is integrable on bounded sets. -/
theorem lintegral_Kker_self_lt_top (hS : IsStripInterval S) (lam : ℝ≥0∞) {W : Set ℂ}
    (hW : Bornology.IsBounded W) :
    ∫⁻ z in W, ENNReal.ofReal (Kker S lam z z).re ∂area < ∞ := by
  obtain ⟨r, hr⟩ := hW.exists_norm_le
  obtain ⟨C, -, hC⟩ := exists_norm_Kker_le_of_norm_le hS lam r
  refine setLIntegral_lt_top_of_le_nnreal (area_lt_top hW).ne ⟨C.toNNReal, fun z hz ↦ ?_⟩
  exact ENNReal.ofReal_le_ofReal ((re_le_norm _).trans (hC z z (hr z hz) (hr z hz)))

end AKMW.Processes

end
