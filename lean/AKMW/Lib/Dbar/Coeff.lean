module

public import AKMW.Lib.Dbar.InPN
public import AKMW.Lib.Dbar.PrintedAsymptotics
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The power series argument (1534-1541)

"Expanding `e^{H_N(z)} h_{N,R}(z) = ∑ c_j z^j` and integrating first in the angular variable, we find,
for some `r_N > 0`, `∫_{r_N}^∞ ∑ |c_j|² r^{2j-2N+1} dr < ∞`. For `j ≥ N - 1`, the exponent of `r` is at
least `-1`, so `c_j = 0`."
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {F : ℂ → ℂ} {c : ℕ → ℂ} {ρ : ℝ} {N : ℕ}

/-- `ρ e^{iθ}`. -/
@[expose] noncomputable def circ (ρ θ : ℝ) : ℂ := ρ * exp (θ * I)

theorem continuous_circ (ρ : ℝ) : Continuous (circ ρ) := by unfold circ; fun_prop

theorem norm_circ (ρ θ : ℝ) : ‖circ ρ θ‖ = |ρ| := by
  rw [circ, norm_mul, norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

theorem circ_pow (ρ θ : ℝ) (j : ℕ) : circ ρ θ ^ j = ρ ^ j * exp (j * θ * I) := by
  rw [circ, mul_pow, ← exp_nat_mul]; congr 2; ring

/-- Orthogonality of the exponentials. -/
theorem integral_exp_mul_conj_exp (j k : ℕ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, exp (j * θ * I) * conj (exp (k * θ * I)) =
      if j = k then 2 * (Real.pi : ℂ) else 0 := by
  have h0 : ∀ θ : ℝ, exp (j * θ * I) * conj (exp (k * θ * I)) = exp (((j : ℂ) - k) * I * θ) :=
    fun θ ↦ by
      rw [← exp_conj, ← exp_add]; congr 1
      simp only [map_mul, map_natCast, conj_ofReal, conj_I]; ring
  simp only [h0]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases h : j = k
  · subst h
    simp only [sub_self, zero_mul, exp_zero, ite_true]
    rw [intervalIntegral.integral_const, real_smul]; push_cast; ring
  · have hne : ((j : ℂ) - k) * I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast h)) I_ne_zero
    rw [integral_exp_mul_complex hne, if_neg h]
    have h1 : exp (((j : ℂ) - k) * I * (Real.pi : ℝ)) =
        exp (((j : ℂ) - k) * I * ((-Real.pi : ℝ) : ℂ)) :=
      exp_eq_exp_iff_exists_int.2 ⟨(j : ℤ) - k, by push_cast; ring⟩
    rw [h1, sub_self, zero_div]

/-- `∑ |c_j| ρ^j < ∞` for an everywhere convergent series. -/
theorem summable_norm_coeff (hc : ∀ z, HasSum (fun j ↦ c j * z ^ j) (F z)) (ρ : ℝ) :
    Summable fun j ↦ ‖c j‖ * |ρ| ^ j :=
  (hc ρ).summable.norm.congr fun j ↦ by rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]

/-- The Fourier coefficients on circles. -/
theorem integral_circ_mul_conj_exp (hc : ∀ z, HasSum (fun j ↦ c j * z ^ j) (F z)) (ρ : ℝ) (k : ℕ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, F (circ ρ θ) * conj (exp (k * θ * I)) =
      2 * Real.pi * (c k * ρ ^ k) := by
  have hn : ∀ (k : ℕ) (θ : ℝ), ‖exp (k * θ * I)‖ = 1 := fun k θ ↦ by
    have := Complex.norm_exp_ofReal_mul_I (k * θ); push_cast at this; exact this
  have h1 := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
    (F := fun (j : ℕ) (θ : ℝ) ↦ c j * circ ρ θ ^ j * conj (exp (k * θ * I)))
    (fun j ↦ ((((continuous_circ ρ).pow j).const_mul (c j)).mul
      (continuous_conj.comp (by fun_prop))).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (by
      have h2 : ∀ (j : ℕ) (θ : ℝ), ‖c j * circ ρ θ ^ j * conj (exp (k * θ * I))‖ =
          ‖c j‖ * |ρ| ^ j := fun j θ ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_circ, RCLike.norm_conj, hn, mul_one]
      simp only [h2, integral_const, smul_eq_mul]
      exact (summable_norm_coeff hc ρ).mul_left _)
  have h3 : ∀ j : ℕ, ∫ θ in Ioo (-Real.pi) Real.pi, c j * circ ρ θ ^ j * conj (exp (k * θ * I)) =
      if j = k then 2 * Real.pi * (c k * ρ ^ k) else 0 := fun j ↦ by
    have h4 : ∀ θ : ℝ, c j * circ ρ θ ^ j * conj (exp (k * θ * I)) =
        c j * ρ ^ j * (exp (j * θ * I) * conj (exp (k * θ * I))) := fun θ ↦ by
      rw [circ_pow]; ring
    simp only [h4]
    rw [integral_const_mul, integral_exp_mul_conj_exp]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]
  simp only [h3] at h1
  have h5 := h1.unique (hasSum_ite_eq k _)
  rw [← h5]
  exact integral_congr_ae (.of_forall fun θ ↦ by
    simp only [tsum_mul_right, (hc (circ ρ θ)).tsum_eq])

/-- Integration in the angular variable (1536): `∫ |F(ρ e^{iθ})|² dθ = 2 π ∑ |c_j|² ρ^{2j}`. -/
theorem hasSum_integral_circ (hF : Continuous F) (hc : ∀ z, HasSum (fun j ↦ c j * z ^ j) (F z))
    (ρ : ℝ) : HasSum (fun j ↦ 2 * Real.pi * (‖c j‖ ^ 2 * ρ ^ (2 * j)))
      (∫ θ in Ioo (-Real.pi) Real.pi, ‖F (circ ρ θ)‖ ^ 2) := by
  have hFc : Continuous fun θ ↦ F (circ ρ θ) := hF.comp (continuous_circ ρ)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    hFc.continuousOn
  have hcont : ∀ j, Continuous fun θ ↦ c j * circ ρ θ ^ j * conj (F (circ ρ θ)) := fun j ↦
    (((continuous_circ ρ).pow j).const_mul (c j)).mul (continuous_conj.comp hFc)
  have h1 := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
    (F := fun (j : ℕ) (θ : ℝ) ↦ c j * circ ρ θ ^ j * conj (F (circ ρ θ)))
    (fun j ↦ (hcont j).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (by
      refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun θ ↦ norm_nonneg _) (fun j ↦ ?_)
        ((summable_norm_coeff hc ρ).mul_right (M * volume.real (Ioo (-Real.pi) Real.pi)))
      have h2 : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ‖c j * circ ρ θ ^ j * conj (F (circ ρ θ))‖ ≤
          ‖c j‖ * |ρ| ^ j * M := fun θ hθ ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_circ, RCLike.norm_conj]
        gcongr; exact hM θ (Ioo_subset_Icc_self hθ)
      have h3 := setIntegral_mono_on ((hcont j).norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (C := ‖c j‖ * |ρ| ^ j * M) (μ := volume) measure_Ioo_lt_top.ne)
        measurableSet_Ioo h2
      rw [setIntegral_const, smul_eq_mul] at h3
      exact h3.trans_eq (by ring))
  have h4 : ∀ j : ℕ, ∫ θ in Ioo (-Real.pi) Real.pi, c j * circ ρ θ ^ j * conj (F (circ ρ θ)) =
      ((2 * Real.pi * (‖c j‖ ^ 2 * ρ ^ (2 * j)) : ℝ) : ℂ) := fun j ↦ by
    have h5 : ∀ θ : ℝ, c j * circ ρ θ ^ j * conj (F (circ ρ θ)) =
        c j * ρ ^ j * conj (F (circ ρ θ) * conj (exp (j * θ * I))) := fun θ ↦ by
      rw [circ_pow, map_mul, conj_conj]; ring
    simp only [h5]
    rw [integral_const_mul, integral_conj, integral_circ_mul_conj_exp hc]
    have h6 := Complex.mul_conj' (c j)
    simp only [map_mul, map_pow, conj_ofReal, map_ofNat]
    push_cast
    rw [← h6]; ring
  simp only [h4] at h1
  have h7 : ∫ θ in Ioo (-Real.pi) Real.pi, ∑' j, c j * circ ρ θ ^ j * conj (F (circ ρ θ)) =
      ((∫ θ in Ioo (-Real.pi) Real.pi, ‖F (circ ρ θ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [tsum_mul_right, (hc (circ ρ θ)).tsum_eq, Complex.mul_conj']
    push_cast; rfl
  rw [h7] at h1
  exact Complex.hasSum_ofReal.1 h1

/-- Polar coordinates: the radial integral of (1537-1539), before inserting the weight. -/
theorem lintegral_polar_eq (hF : Continuous F) (hc : ∀ z, HasSum (fun j ↦ c j * z ^ j) (F z))
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∫⁻ z in {z : ℂ | r < ‖z‖}, ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((‖z‖ ^ (2 * N))⁻¹) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Ioi r,
        ∑' j, ENNReal.ofReal (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1)) := by
  have hm : MeasurableSet {z : ℂ | r < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  set f : ℂ → ℝ≥0∞ := {z : ℂ | r < ‖z‖}.indicator
    fun z ↦ ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((‖z‖ ^ (2 * N))⁻¹) with hf
  have hfm : Measurable f := by
    have := hF.measurable
    exact Measurable.indicator (by fun_prop) hm
  have hpol : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circ p.1 p.2 := fun p ↦ by
    rw [Complex.polarCoord_symm_apply, circ, exp_mul_I]; push_cast; rfl
  have hcm : Measurable fun p : ℝ × ℝ ↦ circ p.1 p.2 := by unfold circ; fun_prop
  rw [← lintegral_indicator hm, ← Complex.lintegral_comp_polarCoord_symm f,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by simp only [hpol]; exact (by fun_prop : Measurable _).aemeasurable)]
  have h1 : ∀ ρ ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal ρ • f (Complex.polarCoord.symm (ρ, θ)) = (Ioi r).indicator (fun ρ ↦
        ENNReal.ofReal (2 * Real.pi) *
          ∑' j, ENNReal.ofReal (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1))) ρ := fun ρ hρ ↦ by
    rw [mem_Ioi] at hρ
    simp only [hpol, smul_eq_mul]
    by_cases hρr : ρ ∈ Ioi r
    · rw [indicator_of_mem hρr]
      have h2 : ∀ θ : ℝ, ENNReal.ofReal ρ * f (circ ρ θ) =
          ENNReal.ofReal (ρ * (ρ ^ (2 * N))⁻¹) * ENNReal.ofReal (‖F (circ ρ θ)‖ ^ 2) := fun θ ↦ by
        have h3 : circ ρ θ ∈ {z : ℂ | r < ‖z‖} := by
          rw [mem_setOf_eq, norm_circ, abs_of_pos hρ]; exact hρr
        rw [hf, indicator_of_mem h3, norm_circ, abs_of_pos hρ, ENNReal.ofReal_mul hρ.le,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        ring
      simp only [h2]
      have hFc : Continuous fun θ ↦ ‖F (circ ρ θ)‖ ^ 2 := (hF.comp (continuous_circ ρ)).norm.pow 2
      have hi : IntegrableOn (fun θ ↦ ‖F (circ ρ θ)‖ ^ 2) (Ioo (-Real.pi) Real.pi) :=
        hFc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hi
          (.of_forall fun θ ↦ by positivity),
        ← (hasSum_integral_circ hF hc ρ).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
          (hasSum_integral_circ hF hc ρ).summable, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h4 : ρ ^ (2 * (j : ℤ) - 2 * N + 1) = ρ ^ (2 * j) * (ρ ^ (2 * N))⁻¹ * ρ := by
        rw [zpow_add_one₀ hρ.ne', zpow_sub₀ hρ.ne', div_eq_mul_inv]
        norm_cast
      rw [h4]; ring
    · rw [indicator_of_notMem hρr]
      have h2 : ∀ θ : ℝ, f (circ ρ θ) = 0 := fun θ ↦ by
        refine indicator_of_notMem ?_ _
        rw [mem_setOf_eq, norm_circ, abs_of_pos hρ]; exact hρr
      simp [h2]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hr.le),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- "For `j ≥ N - 1`, the exponent of `r` is at least `-1`, so `c_j = 0`" (1540-1541). -/
theorem coeff_eq_zero {r : ℝ}
    (hfin : ∫⁻ ρ in Ioi r, ∑' j, ENNReal.ofReal (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1)) < ⊤)
    {j : ℕ} (hj : N - 1 ≤ j) : c j = 0 := by
  by_contra hne
  have h0 : 0 < ‖c j‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
  set r' := max r 1 with hr'
  have h1 : ∫⁻ ρ in Ioi r', ENNReal.ofReal (‖c j‖ ^ 2 * ρ⁻¹) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    refine (setLIntegral_mono' measurableSet_Ioi fun ρ hρ ↦ ?_).trans
      (lintegral_mono_set (Ioi_subset_Ioi (le_max_left r 1)))
    have hρ1 : 1 ≤ ρ := (le_max_right r 1).trans (le_of_lt hρ)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.le_tsum
      (f := fun j ↦ ENNReal.ofReal (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1))) j)
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hρ1 (by omega)
  have h2 : IntegrableOn (fun ρ : ℝ ↦ ‖c j‖ ^ 2 * ρ⁻¹) (Ioi r') := by
    refine ⟨(measurable_inv.const_mul _).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun ρ hρ ↦ ?_)
    have hρ1 : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_right r 1).trans (le_of_lt hρ))
    simp only [Pi.zero_apply]; positivity
  refine not_integrableOn_Ioi_inv (a := r') ((h2.const_mul (‖c j‖ ^ 2)⁻¹).congr
    (.of_forall fun ρ ↦ ?_))
  simp only; field_simp

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s θ : ℝ} {a : ℂ} {g : ℂ → ℂ}

/-- The power series argument (1530-1542) for an entire `g` with `∫ |g|² e^{-Ψ_N} dA < ∞`: with
`e^{H_N(z)} g(z) = ∑ c_j z^j`, the radial integral is finite for some `r_N > 0`, and `c_j = 0` for all
`j ≥ N - 1`; hence `e^{H_N} g` is a polynomial of degree at most `N - 2`. -/
theorem power_series_argument (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hs : 0 < s)
    (hg : Differentiable ℂ g)
    (hfin : ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) ∂area < ⊤) :
    ∃ c : ℕ → ℂ, (∀ z, HasSum (fun j ↦ c j * z ^ j) (exp (HN Q N a s θ z) * g z)) ∧
      (∃ r > 0, ∫⁻ ρ in Ioi r,
        ∑' j, ENNReal.ofReal (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1)) < ⊤) ∧
      (∀ j, N - 1 ≤ j → c j = 0) ∧
      ∀ z, exp (HN Q N a s θ z) * g z = ∑ j ∈ Finset.range (N - 1), c j * z ^ j := by
  set F : ℂ → ℂ := fun z ↦ exp (HN Q N a s θ z) * g z with hF
  have hFd : Differentiable ℂ F := differentiable_HN.cexp.mul hg
  set c : ℕ → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 with hcdef
  have hc : ∀ z, HasSum (fun j ↦ c j * z ^ j) (F z) := fun z ↦ by
    refine (Complex.hasSum_taylorSeries_of_entire hFd 0 z).congr_fun fun j ↦ ?_
    simp only [hcdef, sub_zero, smul_eq_mul]; ring
  obtain ⟨r, C, hr, hC⟩ := exists_abs_hatQ_chart_sub_le hset N a hs θ
  have hr0 : 0 < r := by linarith
  have h1 : ∫⁻ z in {z : ℂ | r < ‖z‖}, ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((‖z‖ ^ (2 * N))⁻¹) < ⊤ := by
    have hm : MeasurableSet {z : ℂ | r < ‖z‖} := measurableSet_lt measurable_const measurable_norm
    have h2 : ∀ z ∈ {z : ℂ | r < ‖z‖}, ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((‖z‖ ^ (2 * N))⁻¹) ≤
        ENNReal.ofReal (Real.exp C) *
          (‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z))) := fun z hz ↦ by
      have hz0 : 0 < ‖z‖ := hr0.trans hz
      have h3 : (‖z‖ ^ (2 * N))⁻¹ = Real.exp (-(2 * N * Real.log ‖z‖)) := by
        rw [Real.exp_neg, show 2 * (N : ℝ) * Real.log ‖z‖ = ((2 * N : ℕ) : ℝ) * Real.log ‖z‖ by
          push_cast; ring, Real.exp_nat_mul, Real.exp_log hz0]
      have h4 := (abs_le.1 (hC z (le_of_lt hz))).2
      rw [exp_neg_PsiN, h3, hF, enorm_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      calc _ ≤ ‖exp (HN Q N a s θ z)‖ₑ ^ 2 * ‖g z‖ₑ ^ 2 * (ENNReal.ofReal (Real.exp C) *
            ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal)))) := by
            gcongr
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
        _ = _ := by ring
    refine (setLIntegral_mono' hm h2).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt ?_)
    rw [lintegral_area'] at hfin
    exact (ENNReal.mul_lt_top_iff.1 hfin).elim (fun h ↦ h.2) (fun h ↦ h.elim
      (fun h ↦ absurd h (ENNReal.ofReal_pos.2 (by positivity)).ne') (fun h ↦ by rw [h]; simp))
  rw [lintegral_polar_eq hFd.continuous hc hr0 N] at h1
  have h2 : ∫⁻ ρ in Ioi r, ∑' j, ENNReal.ofReal
      (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1)) < ⊤ :=
    (ENNReal.mul_lt_top_iff.1 h1).elim (fun h ↦ h.2) (fun h ↦ h.elim
      (fun h ↦ absurd h (ENNReal.ofReal_pos.2 (by positivity)).ne') (fun h ↦ by rw [h]; simp))
  have h3 : ∀ j, N - 1 ≤ j → c j = 0 := fun j hj ↦ coeff_eq_zero h2 hj
  refine ⟨c, hc, ⟨r, hr0, h2⟩, h3, fun z ↦ ?_⟩
  refine (hc z).unique (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_)
  rw [h3 j (by simpa using hj), zero_mul]

end AKMW.Dbar

end
