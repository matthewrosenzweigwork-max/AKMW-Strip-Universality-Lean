module

public import TauCeti.Analysis.Complex.Liouville
public import TauCeti.Analysis.Complex.LogOneAddNormSq
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The degree constraint (1529-1542)

An entire function `G` with `∫_{|z| ≥ r} |G|² |z|^{-2N} < ∞` is a polynomial of degree at most
`N - 2`. The mean value inequality on `B(z, |z|/2)` gives `G = o(|z|^{N-1})`; this replaces the
expansion in powers and integration in the angular variable.
-/

open MeasureTheory Filter Topology Set Metric Complex Bornology Asymptotics

public section

namespace AKMW.Dbar

variable {G : ℂ → ℂ} {N : ℕ} {r : ℝ}

theorem norm_sq_le_setIntegral (hG : Differentiable ℂ G) (z : ℂ) (ρ : ℝ) :
    volume.real (ball z ρ) * ‖G z‖ ^ 2 ≤ ∫ w in ball z ρ, ‖G w‖ ^ 2 := by
  have h1 : ContDiff ℝ 2 fun w ↦ ‖G w‖ ^ 2 :=
    ((hG.contDiff (n := 2)).restrict_scalars ℝ).norm_sq ℝ
  refine TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
    (f := fun w ↦ ‖G w‖ ^ 2) h1.contDiffOn h1.continuous.continuousOn fun w _ ↦ ?_
  rw [TauCeti.laplacian_norm_sq_of_analyticAt (hG.analyticAt w)]
  positivity

theorem volume_real_ball (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball z ρ) = Real.pi * ρ ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ]
  simp [mul_comm]

/-- The growth bound: `|G(z)|² ≤ C |z|^{2N-2} ∫_{|w| ≥ |z|/2} |G|² |w|^{-2N}`. -/
theorem norm_sq_le_tail (hG : Differentiable ℂ G) (hr : 0 < r)
    (hi : IntegrableOn (fun w ↦ ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) {w | r ≤ ‖w‖}) {z : ℂ}
    (hz : 2 * r ≤ ‖z‖) :
    ‖G z‖ ^ 2 * ‖z‖ ^ 2 ≤ 4 / Real.pi * 2 ^ (2 * N) * ‖z‖ ^ (2 * N) *
      ∫ w in {w | ‖z‖ / 2 ≤ ‖w‖}, ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have h1 := norm_sq_le_setIntegral hG z (‖z‖ / 2)
  rw [volume_real_ball z (by positivity)] at h1
  have hsub : ball z (‖z‖ / 2) ⊆ {w | ‖z‖ / 2 ≤ ‖w‖} := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
    have := norm_sub_norm_le z w
    rw [mem_setOf_eq]; linarith
  have hsub2 : {w : ℂ | ‖z‖ / 2 ≤ ‖w‖} ⊆ {w | r ≤ ‖w‖} := fun w hw ↦ by
    rw [mem_setOf_eq] at hw ⊢; linarith
  have hi2 := hi.mono_set hsub2
  have hm : MeasurableSet {w : ℂ | ‖z‖ / 2 ≤ ‖w‖} := measurableSet_le measurable_const measurable_norm
  have h2 : ∫ w in ball z (‖z‖ / 2), ‖G w‖ ^ 2 ≤ ∫ w in ball z (‖z‖ / 2),
      (2 * ‖z‖) ^ (2 * N) * (‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) := by
    refine setIntegral_mono_on ?_ ((hi2.mono_set hsub).const_mul _) measurableSet_ball fun w hw ↦ ?_
    · exact ((hG.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall z (‖z‖ / 2))).mono_set ball_subset_closedBall
    · have hw1 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) (hsub hw)
      have hw2 : ‖w‖ ≤ 2 * ‖z‖ := by
        rw [mem_ball, dist_eq_norm] at hw
        have := norm_le_norm_add_norm_sub' w z
        linarith
      have h3 : 1 ≤ (2 * ‖z‖) ^ (2 * N) * (‖w‖ ^ (2 * N))⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        gcongr
      calc ‖G w‖ ^ 2 ≤ ‖G w‖ ^ 2 * ((2 * ‖z‖) ^ (2 * N) * (‖w‖ ^ (2 * N))⁻¹) :=
            le_mul_of_one_le_right (by positivity) h3
        _ = _ := by ring
  have h3 : ∫ w in ball z (‖z‖ / 2), ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹ ≤
      ∫ w in {w | ‖z‖ / 2 ≤ ‖w‖}, ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹ :=
    setIntegral_mono_set hi2 (.of_forall fun w ↦ by simp only [Pi.zero_apply]; positivity)
      hsub.eventuallySubset
  rw [integral_const_mul] at h2
  have h4 := (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hpi := Real.pi_pos
  rw [mul_pow] at h4
  calc ‖G z‖ ^ 2 * ‖z‖ ^ 2 = 4 / Real.pi * (Real.pi * (‖z‖ / 2) ^ 2 * ‖G z‖ ^ 2) := by
        field_simp; ring
    _ ≤ 4 / Real.pi * (2 ^ (2 * N) * ‖z‖ ^ (2 * N) *
        ∫ w in {w | ‖z‖ / 2 ≤ ‖w‖}, ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) := by gcongr
    _ = _ := by ring

/-- `G = o(|z|^{N-1})` at infinity. -/
theorem isLittleO_of_integrableOn (hG : Differentiable ℂ G) (hN : 0 < N) (hr : 0 < r)
    (hi : IntegrableOn (fun w ↦ ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) {w | r ≤ ‖w‖}) :
    G =o[cobounded ℂ] fun z ↦ z ^ (N - 1) := by
  set T : ℝ → ℝ := fun ρ ↦ ∫ w in {w | ρ ≤ ‖w‖}, ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹ with hT
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have hanti : Antitone fun ρ : ℝ ↦ {w : ℂ | ρ ≤ ‖w‖} := fun ρ ρ' h w hw ↦ by
      rw [mem_setOf_eq] at hw ⊢; exact h.trans hw
    have h := tendsto_setIntegral_of_antitone (μ := volume)
      (f := fun w : ℂ ↦ ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹)
      (fun ρ : ℝ ↦ measurableSet_le measurable_const measurable_norm) hanti ⟨r, hi⟩
    have he : ⋂ ρ : ℝ, {w : ℂ | ρ ≤ ‖w‖} = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw ↦ ?_
      have := mem_iInter.1 hw (‖w‖ + 1)
      rw [mem_setOf_eq] at this; linarith
    rwa [he, Measure.restrict_empty, integral_zero_measure] at h
  set K : ℝ := 4 / Real.pi * 2 ^ (2 * N) with hK
  have hK0 : 0 < K := by have := Real.pi_pos; positivity
  rw [isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ ρ : ℝ in atTop, T (ρ / 2) < ε ^ 2 / K :=
    (hTlim.comp (tendsto_id.atTop_div_const two_pos)).eventually_lt_const (by positivity)
  have h2 : ∀ᶠ z : ℂ in cobounded ℂ, T (‖z‖ / 2) < ε ^ 2 / K := tendsto_norm_cobounded_atTop.eventually h1
  filter_upwards [h2, tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * r)] with z hz1 hz2
  have hz0 : 0 < ‖z‖ := by linarith
  have h3 := norm_sq_le_tail hG hr hi hz2
  have h4 : ‖z‖ ^ (2 * N) = (‖z‖ ^ (N - 1)) ^ 2 * ‖z‖ ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h5 : ‖G z‖ ^ 2 ≤ (ε * ‖z‖ ^ (N - 1)) ^ 2 := by
    refine le_of_mul_le_mul_right (h3.trans ?_) (by positivity : 0 < ‖z‖ ^ 2)
    calc K * ‖z‖ ^ (2 * N) * T (‖z‖ / 2) ≤ K * ‖z‖ ^ (2 * N) * (ε ^ 2 / K) := by gcongr
      _ = _ := by rw [h4]; field_simp
  rw [norm_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h5

/-- (1529-1542): the polynomial has degree at most `N - 2`; for `N = 1` it is zero. -/
theorem exists_polynomial_of_integrableOn (hG : Differentiable ℂ G) (hN : 0 < N) (hr : 0 < r)
    (hi : IntegrableOn (fun w ↦ ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) {w | r ≤ ‖w‖}) :
    ∃ P : Polynomial ℂ, P.degree < ((N - 1 : ℕ) : WithBot ℕ) ∧ G = fun z ↦ P.eval z := by
  have ho := isLittleO_of_integrableOn hG hN hr hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rcases n with _ | n
  · refine ⟨0, by simp [Polynomial.degree_zero, WithBot.bot_lt_coe], ?_⟩
    have h1 : Tendsto G (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine (isLittleO_one_iff ℂ).1 (ho.congr_right fun z ↦ by simp)
    have h2 := hG.eq_const_of_tendsto_cocompact h1
    rw [h2]; ext z; simp
  · obtain ⟨P, hP, hPe⟩ := hG.exists_eq_polynomial_eval_of_isLittleO_pow (n := n)
      (by simpa using ho)
    refine ⟨P, ?_, hPe⟩
    have : P.natDegree < n + 1 + 1 - 1 := by omega
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast this)

end AKMW.Dbar

end
