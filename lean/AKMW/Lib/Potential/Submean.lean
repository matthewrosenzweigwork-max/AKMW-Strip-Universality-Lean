module

public import AKMW.Lib.Potential.HatQGlobal
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.BallPotential
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The submean inequality for `hatQ` and the pointwise bound `hatQ ≤ Q` (paper 916-918)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- The logarithm satisfies the submean inequality on discs. -/
theorem log_mul_le_setIntegral_ball {x c : ℂ} (hx : x ≠ c) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) * Real.log ‖x - c‖ ≤ ∫ y in ball c r, Real.log ‖x - y‖ := by
  have hd : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hker : ∀ z : ℂ, Real.log ‖z‖ = -(2 * Real.pi) * TauCeti.planarNewtonianKernel z := by
    intro z
    rw [TauCeti.planarNewtonianKernel_def]
    field_simp
  have h1 : ∫ y in ball c r, Real.log ‖x - y‖ =
      -(2 * Real.pi) * ∫ y in ball c r, TauCeti.planarNewtonianKernel (x - y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ hker _)
  rcases le_total r ‖x - c‖ with h | h
  · rw [h1, TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub h, hker]
    exact le_of_eq (by ring)
  · rw [h1, TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le h]
    have h2 : volume.real (ball c r) = Real.pi * r ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr.le, mul_comm]
      rfl
    rw [h2]
    set d := ‖x - c‖ with hddef
    have h3 : Real.log (d ^ 2 / r ^ 2) ≤ d ^ 2 / r ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
    have h4 : r ^ 2 * (2 * Real.log d - 2 * Real.log r) ≤ d ^ 2 - r ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
      have h6 : r ^ 2 * (d ^ 2 / r ^ 2 - 1) = d ^ 2 - r ^ 2 := by field_simp
      rw [h6] at h5
      exact_mod_cast h5
    have h7 := mul_le_mul_of_nonneg_left h4 (Real.pi_pos.le)
    nlinarith [h7]

/-- The logarithm is integrable on the product of a disc and a compactly supported measure. -/
theorem integrable_log_ball_prod [IsFiniteMeasure μ] (hμ : IsCompact μ.support) (c : ℂ) (r : ℝ) :
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) ((volume.restrict (ball c r)).prod μ) := by
  obtain ⟨R, hR0, hR⟩ := exists_ae_norm_le hμ
  refine integrable_log_prod_swap (integrable_log_prod (R := max R (‖c‖ + |r|)) ENNReal.one_ne_top ?_
    (hR.mono fun z hz ↦ hz.trans (le_max_left _ _)))
  rw [one_smul]
  refine Measure.restrict_mono (fun z hz ↦ ?_) le_rfl
  rw [mem_closedBall_zero_iff]
  refine le_trans ?_ (le_max_right _ _)
  rw [mem_ball, dist_eq_norm] at hz
  linarith [norm_sub_norm_le z c, le_abs_self r]

/-- `hatQ` is integrable on discs. -/
theorem IsMinimizer.integrableOn_ball (h : IsMinimizer Q σ) (c : ℂ) (r : ℝ) :
    IntegrableOn (realHat Q σ) (ball c r) := by
  have := h.prob
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (integrable_const _).add
    ((integrable_log_ball_prod h.compact c r).integral_prod_left.const_mul 2)

/-- The submean inequality for `hatQ` on discs. -/
theorem IsMinimizer.submean (h : IsMinimizer Q σ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) * realHat Q σ c ≤ ∫ z in ball c r, realHat Q σ z := by
  have := h.prob
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi := integrable_log_ball_prod h.compact c r
  have h1 : ∫ z in ball c r, realHat Q σ z = volume.real (ball c r) * potConst Q σ +
      2 * ∫ z in ball c r, ∫ w, Real.log ‖z - w‖ ∂σ := by
    simp only [realHat]
    rw [integral_add (integrable_const _) (hi.integral_prod_left.const_mul 2), integral_const,
      integral_const_mul, smul_eq_mul, measureReal_restrict_apply_univ]
  have h2 : ∫ z in ball c r, ∫ w, Real.log ‖z - w‖ ∂σ =
      ∫ w, (∫ z in ball c r, Real.log ‖z - w‖) ∂σ := by
    rw [integral_integral_swap hi]
  have h3 : volume.real (ball c r) * ∫ w, Real.log ‖c - w‖ ∂σ ≤
      ∫ w, (∫ z in ball c r, Real.log ‖z - w‖) ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((h.integrable_log c).const_mul _) hi.integral_prod_right ?_
    have h4 : ∀ᵐ w ∂σ, w ≠ c := by rw [ae_iff]; simpa using h.finiteEnergy.noAtom c
    filter_upwards [h4] with w hw
    have h5 := log_mul_le_setIntegral_ball hw hr
    simp only [norm_sub_rev w] at h5
    exact h5
  rw [h1, h2, realHat]
  nlinarith [h3]

/-- If a real upper bound holds almost everywhere near `c`, it holds at `c`. -/
theorem IsMinimizer.realHat_le_of_ae (h : IsMinimizer Q σ) {c : ℂ} {b r : ℝ} (hr : 0 < r)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball c r), realHat Q σ z ≤ b) :
    realHat Q σ c ≤ b := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 := h.submean c hr
  have h2 := integral_mono_ae (h.integrableOn_ball c r) (integrable_const b) hb
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h2
  have h3 : 0 < volume.real (ball c r) :=
    ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  exact le_of_mul_le_mul_left (h1.trans h2) h3

/-- `hatQ ≤ Q` at every point where `Q` is upper semicontinuous, in particular wherever `Q` is
continuous (916-918). -/
theorem IsMinimizer.hatQ_le (h : IsMinimizer Q σ) {c : ℂ} (hc : UpperSemicontinuousAt Q c) :
    hatQ Q σ c ≤ Q c := by
  rw [h.hatQ_eq]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hbt
  · exact le_top
  have hbb : b ≠ ⊥ := (bot_le.trans_lt hb).ne'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc b hb)
  rw [← EReal.coe_toReal hbt hbb, EReal.coe_le_coe_iff]
  refine h.realHat_le_of_ae hr ((ae_restrict_iff' measurableSet_ball).2 ?_)
  filter_upwards [h.ae_hatQ_le] with z h1 h2
  rw [h.hatQ_eq] at h1
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hbt hbb]
  exact h1.trans (hball z h2).le

/-- `hatQ = Q` at points of the support where `Q` is upper semicontinuous. -/
theorem IsMinimizer.hatQ_eq_of_mem (h : IsMinimizer Q σ) {c : ℂ} (hc : UpperSemicontinuousAt Q c)
    (hs : c ∈ σ.support) : hatQ Q σ c = Q c := le_antisymm (h.hatQ_le hc) (h.le_hatQ hs)

end AKMW.Potential

end
