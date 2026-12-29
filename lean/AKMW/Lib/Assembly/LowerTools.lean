module

public import AKMW.Lib.Fourier.Plancherel
public import AKMW.Lib.Processes.Area
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Tools for the lower bound on the diagonal

Cutoff functions, the submean inequality on unit discs, Minkowski's inequality with a weight, and
two limits of weighted integrals over compact sets.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Assembly

/-- The cutoff functions `χ_R` of (1434-1435). -/
theorem exists_cutoffs : ∃ (χ : ℝ → ℂ → ℝ) (Cχ : ℝ), ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
    (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
    (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  refine ⟨fun R z ↦ b (R⁻¹ • z), C, fun R hR ↦ ⟨hb.comp (contDiff_const_smul _), fun z hz ↦ ?_,
    ?_, fun z ↦ ⟨b.nonneg, b.le_one⟩, fun z ↦ ?_⟩⟩
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    rw [mem_ball_zero_iff] at hz
    exact (inv_mul_le_one₀ hR).2 hz.le
  · have h1 : tsupport (fun z : ℂ ↦ b (R⁻¹ • z)) ⊆ closedBall 0 (3 / 2 * R) := by
      refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
      have h2 : R⁻¹ • z ∈ ball (0 : ℂ) (3 / 2) := by
        have : R⁻¹ • z ∈ Function.support b := hz
        rwa [b.support_eq] at this
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_lt_iff₀ hR] at h2
      rw [mem_closedBall_zero_iff]; linarith
    exact h1.trans (closedBall_subset_ball (by linarith))
  · rw [fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
    gcongr
    exact hC _

/-- The submean inequality on a disc of radius `1`, which has area `1`. -/
theorem enorm_sq_le_lintegral_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    ‖g z‖ₑ ^ 2 ≤ ∫⁻ v in ball z 1, ‖g v‖ₑ ^ 2 ∂area := by
  have hpi := Real.pi_pos
  have hvol : volume.real (ball z 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]; simp
  have h1 := TauCeti.mul_norm_sq_le_setIntegral_ball (μ := volume) (x := z) (r := 1)
    hg.differentiableOn hg.continuous.continuousOn
  have hgi : IntegrableOn (fun W ↦ ‖g W‖ ^ 2) (ball z 1) :=
    ((hg.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall z 1)).mono_set ball_subset_closedBall
  rw [hvol] at h1
  have h2 : ∫⁻ v in ball z 1, ‖g v‖ₑ ^ 2 = ENNReal.ofReal (∫ u in ball z 1, ‖g u‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun v ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [area, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, h2,
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_inv_mul_iff₀ hpi]
  exact h1

/-- The norm of `L²(M dA)`, with values in `[0, ∞]`. -/
@[expose] noncomputable def wnorm (M : ℂ → ℝ≥0∞) (g : ℂ → ℂ) : ℝ≥0∞ :=
  (∫⁻ z, ‖g z‖ₑ ^ 2 * M z ∂area) ^ (1 / 2 : ℝ)

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem wnorm_sq (M : ℂ → ℝ≥0∞) (g : ℂ → ℂ) :
    wnorm M g ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 * M z ∂area := rpow_half_sq _

theorem wnorm_eq_eLpNorm {M : ℂ → ℝ≥0∞} (hM : Measurable M) {g : ℂ → ℂ} (hg : Measurable g) :
    wnorm M g = eLpNorm g 2 (area.withDensity M) := by
  rw [← sq_rpow_half (eLpNorm g 2 _), Fourier.eLpNorm_two_sq hg.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hM (by fun_prop), wnorm]
  congr 1
  exact lintegral_congr fun z ↦ mul_comm _ _

/-- Minkowski's inequality in `L²(M dA)`. -/
theorem wnorm_add_le {M : ℂ → ℝ≥0∞} (hM : Measurable M) {f g : ℂ → ℂ} (hf : Measurable f)
    (hg : Measurable g) : wnorm M (f + g) ≤ wnorm M f + wnorm M g := by
  rw [wnorm_eq_eLpNorm hM (hf.add hg), wnorm_eq_eLpNorm hM hf, wnorm_eq_eLpNorm hM hg]
  exact eLpNorm_add_le one_le_two

/-- Uniform convergence of the exponents gives convergence of the weighted integrals. -/
theorem tendsto_lintegral_exp {Ψ : ℕ → ℂ → ℝ} {Ψ' : ℂ → ℝ} {K : Set ℂ} (hK : MeasurableSet K)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ K, |Ψ j z - Ψ' z| ≤ ε) (g : ℂ → ℝ≥0∞) :
    Tendsto (fun j ↦ ∫⁻ z in K, g z * ENNReal.ofReal (Real.exp (-Ψ j z)) ∂area) atTop
      (𝓝 (∫⁻ z in K, g z * ENNReal.ofReal (Real.exp (-Ψ' z)) ∂area)) := by
  have key (Ψ₁ Ψ₂ : ℂ → ℝ) (ε : ℝ) (h1 : ∀ z ∈ K, |Ψ₁ z - Ψ₂ z| ≤ ε) :
      ∫⁻ z in K, g z * ENNReal.ofReal (Real.exp (-Ψ₁ z)) ∂area ≤ ENNReal.ofReal (Real.exp ε) *
        ∫⁻ z in K, g z * ENNReal.ofReal (Real.exp (-Ψ₂ z)) ∂area := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hK fun z hz ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    gcongr
    linarith [(abs_le.1 (h1 z hz)).1]
  set X := ∫⁻ z in K, g z * ENNReal.ofReal (Real.exp (-Ψ' z)) ∂area
  have hlim (u : ℝ) : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (u * ε)) * X) (𝓝[>] 0)
      (𝓝 X) := by
    have h2 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (u * ε))) (𝓝[>] 0) (𝓝 1) := by
      have h3 : Continuous fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (u * ε)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h4 := h3.tendsto 0
      simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (b := X) h2 (.inl one_ne_zero)
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨ε, h5, h6⟩ := (((tendsto_order.1 (hlim (-1))).1 x hx).and self_mem_nhdsWithin).exists
    filter_upwards [h ε h6] with j hj
    have h7 := key Ψ' (Ψ j) ε fun z hz ↦ by rw [abs_sub_comm]; exact hj z hz
    refine h5.trans_le ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (-1 * ε)) * (ENNReal.ofReal (Real.exp ε) *
          ∫⁻ z in K, g z * ENNReal.ofReal (Real.exp (-Ψ j z)) ∂area) := by gcongr
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]; simp
  · obtain ⟨ε, h5, h6⟩ := (((tendsto_order.1 (hlim 1)).2 x hx).and self_mem_nhdsWithin).exists
    filter_upwards [h ε h6] with j hj
    refine (key (Ψ j) Ψ' ε hj).trans_lt ?_
    rwa [one_mul] at h5

/-- Convergence of the weights in `L¹(K)` gives convergence of the weighted integrals of functions
that are bounded on `K`. -/
theorem tendsto_lintegral_weight {M : ℕ → ℂ → ℝ≥0∞} {m : ℂ → ℝ} {K : Set ℂ} (hK : MeasurableSet K)
    (hM : ∀ᶠ j in atTop, Measurable (M j)) (hfin : ∀ᶠ j in atTop, ∀ z, M j z ≠ ⊤)
    (hm : Measurable m) (hm0 : ∀ z, 0 ≤ m z)
    (hL : Tendsto (fun j ↦ ∫⁻ z in K, ‖(M j z).toReal - m z‖ₑ ∂area) atTop (𝓝 0))
    {g : ℂ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤) (hg : ∀ z ∈ K, g z ≤ B) :
    Tendsto (fun j ↦ ∫⁻ z in K, g z * M j z ∂area) atTop
      (𝓝 (∫⁻ z in K, g z * ENNReal.ofReal (m z) ∂area)) := by
  set X := ∫⁻ z in K, g z * ENNReal.ofReal (m z) ∂area
  have hδ : Tendsto (fun j ↦ B * ∫⁻ z in K, ‖(M j z).toReal - m z‖ₑ ∂area) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL (.inr hB)
  have key (u v : ℂ → ℝ≥0∞) (e : ℂ → ℝ≥0∞) (he : Measurable e) (h : ∀ z, u z ≤ v z + e z) :
      ∫⁻ z in K, g z * u z ∂area ≤ ∫⁻ z in K, g z * v z ∂area + B * ∫⁻ z in K, e z ∂area := by
    rw [← lintegral_const_mul' _ _ hB, ← lintegral_add_right _ (he.const_mul B)]
    refine setLIntegral_mono' hK fun z hz ↦ ?_
    calc g z * u z ≤ g z * v z + g z * e z := by rw [← mul_add]; gcongr; exact h z
      _ ≤ _ := by gcongr; exact hg z hz
  have h1 : ∀ᶠ j in atTop, ∫⁻ z in K, g z * M j z ∂area ≤
      X + B * ∫⁻ z in K, ‖(M j z).toReal - m z‖ₑ ∂area := by
    filter_upwards [hM, hfin] with j h2 h3
    refine key _ _ _ (by fun_prop) fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (hm0 z) (abs_nonneg _)]
    conv_lhs => rw [← ENNReal.ofReal_toReal (h3 z)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((M j z).toReal - m z)])
  have h2 : ∀ᶠ j in atTop, X - B * ∫⁻ z in K, ‖(M j z).toReal - m z‖ₑ ∂area ≤
      ∫⁻ z in K, g z * M j z ∂area := by
    filter_upwards [hM, hfin] with j h2 h3
    refine tsub_le_iff_right.2 (key _ _ _ (by fun_prop) fun z ↦ ?_)
    calc ENNReal.ofReal (m z)
        ≤ ENNReal.ofReal ((M j z).toReal + |(M j z).toReal - m z|) :=
          ENNReal.ofReal_le_ofReal (by
            have := neg_abs_le ((M j z).toReal - m z)
            linarith)
      _ = M j z + ‖(M j z).toReal - m z‖ₑ := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _),
            ENNReal.ofReal_toReal (h3 z), Real.eNorm_eq_ofReal_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ h2 h1
  · simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := X)) hδ (.inr ENNReal.zero_ne_top)
  · simpa using (tendsto_const_nhds (x := X)).add hδ

/-- The passage to the limit in (1562-1577), for fixed `R`. -/
theorem le_of_eventually_le {u c e x : ℝ≥0∞} {l E X : ℕ → ℝ≥0∞} (hc : c ≠ ⊤) (he : e ≠ ⊤)
    (hx : x ≠ ⊤) (hE : Tendsto E atTop (𝓝 e)) (hX : Tendsto X atTop (𝓝 x))
    (hl : liminf l atTop ≠ ⊤) (h : ∀ᶠ j in atTop, u ≤ c * E j + l j * (X j + E j)) :
    u ≤ c * e + liminf l atTop * (x + e) := by
  have h1 (t : ℝ≥0∞) (ht : liminf l atTop < t) (htt : t ≠ ⊤) : u ≤ c * e + t * (x + e) := by
    have h2 : Tendsto (fun j ↦ c * E j + t * (X j + E j)) atTop (𝓝 (c * e + t * (x + e))) :=
      (ENNReal.Tendsto.const_mul hE (.inr hc)).add
        (ENNReal.Tendsto.const_mul (hX.add hE) (.inr htt))
    refine ge_of_tendsto_of_frequently h2 ?_
    refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) ht).and_eventually h).mono ?_
    rintro j ⟨h3, h4⟩
    exact h4.trans (by gcongr)
  have h5 : (𝓝[>] liminf l atTop).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hl.lt_top⟩
  have h6 : Tendsto (fun t ↦ c * e + t * (x + e)) (𝓝[>] liminf l atTop)
      (𝓝 (c * e + liminf l atTop * (x + e))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (tendsto_id.mono_left nhdsWithin_le_nhds) (.inr (ENNReal.add_ne_top.2 ⟨hx, he⟩)))
  refine ge_of_tendsto h6 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hl.lt_top)] with t h7 h8
  exact h1 t h7 (ne_of_lt h8)

end AKMW.Assembly

end
