module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# The graphs `x = g(±√y)` (657-662, 705-706)

For `g(t) = t³ q(t)` with `q` real analytic, `y ↦ g(√y)` is `C¹` on `[0, y₀)` with zero value and
slope at `0`, analytic for `y > 0`, and its second derivative is `O(1/y)`.
-/

open Filter Topology Set
open scoped ContDiff

public section

namespace AKMW.Geometry

theorem sq_factor {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) (h0 : F 0 = 0) (h1 : deriv F 0 = 0) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ∀ᶠ s in 𝓝 0, F s = s ^ 2 * φ s := by
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨φ, hφ, h3⟩ := (natCast_le_analyticOrderAt h).1 h2
  exact ⟨φ, hφ, by simpa using h3⟩

/-- The parametrization by the signed square root of the height (657-658): there is an analytic
`B` with `B(0) = 0`, `B(S)` of the sign of `S`, and `B(S)² - F(B(S))² = S²`; moreover
`2 B F(B)` vanishes to third order. -/
theorem exists_sqrt_param {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) (h0 : F 0 = 0) (h1 : deriv F 0 = 0) :
    ∃ B : ℝ → ℝ, AnalyticAt ℝ B 0 ∧ B 0 = 0 ∧
      (∀ᶠ S in 𝓝 0, B S ^ 2 - F (B S) ^ 2 = S ^ 2 ∧ 0 ≤ S * B S) ∧
      ∃ q : ℝ → ℝ, AnalyticAt ℝ q 0 ∧ ∀ᶠ S in 𝓝 0, 2 * B S * F (B S) = S ^ 3 * q S := by
  obtain ⟨φ, hφ, hF⟩ := sq_factor h h0 h1
  set A : ℝ → ℝ := fun s ↦ s * √(1 - (s * φ s) ^ 2) with hA
  have hid : AnalyticAt ℝ (fun s : ℝ ↦ s) 0 := analyticAt_id
  have hrad : AnalyticAt ℝ (fun s ↦ 1 - (s * φ s) ^ 2) 0 :=
    analyticAt_const.sub ((hid.mul hφ).pow 2)
  have hsq : AnalyticAt ℝ (fun s ↦ √(1 - (s * φ s) ^ 2)) 0 :=
    (hrad.contDiffAt.sqrt (by simp)).analyticAt
  have hAan : AnalyticAt ℝ A 0 := hid.mul hsq
  have hA0 : A 0 = 0 := by simp [hA]
  have hAd : HasDerivAt A 1 0 := by
    have := (hasDerivAt_id' (0 : ℝ)).fun_mul hsq.differentiableAt.hasDerivAt
    simpa [hA] using this
  have hAd' : deriv A 0 ≠ 0 := by rw [hAd.deriv]; norm_num
  set B := hAan.hasStrictDerivAt.localInverse _ _ _ hAd' with hB
  have hBan : AnalyticAt ℝ B 0 := by
    have := hAan.analyticAt_localInverse hAd'
    rwa [hA0] at this
  have hB0 : B 0 = 0 := by
    have : B (A 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hA0] at this
  have hAB : ∀ᶠ S in 𝓝 0, A (B S) = S := by
    have : ∀ᶠ S in 𝓝 (A 0), A (B S) = S := HasStrictDerivAt.eventually_right_inverse ..
    rwa [hA0] at this
  have hBT : Tendsto B (𝓝 0) (𝓝 0) := by
    have := hBan.continuousAt.tendsto
    rwa [hB0] at this
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 - (s * φ s) ^ 2 :=
    hrad.continuousAt.eventually (lt_mem_nhds (by simp))
  have hd := hBan.differentiableAt
  -- `B` vanishes at `0`, hence `B(S) = S β(S)`
  obtain ⟨β, hβ, hBβ⟩ : ∃ β : ℝ → ℝ, AnalyticAt ℝ β 0 ∧ ∀ᶠ S in 𝓝 0, B S = S * β S := by
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt B 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hBan]
      intro i hi
      interval_cases i
      simpa using hB0
    obtain ⟨β, hβ, h3⟩ := (natCast_le_analyticOrderAt hBan).1 h2
    exact ⟨β, hβ, by simpa using h3⟩
  refine ⟨B, hBan, hB0, ?_, fun S ↦ 2 * β S ^ 3 * φ (B S), ?_, ?_⟩
  · filter_upwards [hAB, hBT.eventually hF, hBT.eventually hpos] with S a1 a2 a3
    have a4 : (√(1 - (B S * φ (B S)) ^ 2)) ^ 2 = 1 - (B S * φ (B S)) ^ 2 := Real.sq_sqrt a3.le
    have a1 : B S * √(1 - (B S * φ (B S)) ^ 2) = S := a1
    constructor
    · rw [a2]
      conv_rhs => rw [← a1, mul_pow, a4]
      ring
    · have h4 : S * B S = √(1 - (B S * φ (B S)) ^ 2) * (B S * B S) := by linear_combination (-B S) * a1
      rw [h4]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · have h3 : AnalyticAt ℝ φ (B 0) := by rwa [hB0]
    exact (analyticAt_const.mul (hβ.pow 3)).mul (AnalyticAt.fun_comp h3 hBan)
  · filter_upwards [hBβ, hBT.eventually hF] with S a1 a2
    rw [a2]
    linear_combination (2 * φ (B S)) * (B S ^ 2 + B S * (S * β S) + (S * β S) ^ 2) * a1

/-- (658-662, 705-706) The arc `y ↦ g(√y)` for `g(S) = S³ q(S)`, `q` analytic. -/
theorem sqrt_arc {q f : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) {Y : ℝ} (hY : 0 < Y)
    (hf : ∀ y ∈ Ico 0 Y, f y = √y ^ 3 * q √y) :
    ∃ y₀ ∈ Ioo 0 Y, ∃ C, ∀ y₁ ∈ Ioc 0 y₀, ContDiffOn ℝ 1 f (Ico 0 y₁) ∧ f 0 = 0 ∧
      HasDerivWithinAt f 0 (Ico 0 y₁) 0 ∧ AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧
      ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y := by
  -- `r = 3 q + S q'`, so that `(S³ q)' = S² r`
  set r : ℝ → ℝ := fun S ↦ 3 * q S + S * deriv q S with hr
  have hid : AnalyticAt ℝ (fun s : ℝ ↦ s) 0 := analyticAt_id
  have hran : AnalyticAt ℝ r 0 := (analyticAt_const.mul hq).add (hid.mul hq.deriv)
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1
    (hq.eventually_analyticAt.and (hran.eventually_analyticAt.and
      ((hran.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (hran.deriv.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))))))
  set y₀ := min (min (Y / 2) 1) (ε ^ 2 / 2) with hy₀
  have hy₀0 : 0 < y₀ := by positivity
  have l1 : y₀ ≤ Y / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : y₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : y₀ ≤ ε ^ 2 / 2 := min_le_right _ _
  have hS : ∀ y ∈ Ico 0 y₀, dist √y 0 < ε := by
    intro y hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' hε]
    have := hy.2; have := pow_pos hε 2; linarith
  set u : ℝ → ℝ := fun y ↦ √y * r √y / 2 with hu
  have hder : ∀ y ∈ Ioo 0 y₀, HasDerivAt f (u y) y := by
    intro y hy
    have hs : 0 < √y := Real.sqrt_pos.2 hy.1
    have h1 := (hA (hS y ⟨hy.1.le, hy.2⟩)).1.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun S : ℝ ↦ S ^ 3 * q S) (√y ^ 2 * r √y) √y := by
      refine ((hasDerivAt_pow 3 √y).fun_mul h1).congr_deriv ?_
      simp only [hr]; norm_num; ring
    have h3 := h2.comp y (Real.hasDerivAt_sqrt hy.1.ne')
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [hu]; field_simp
    · filter_upwards [Ioo_mem_nhds hy.1 (hy.2.trans_le (l1.trans (by linarith : Y / 2 ≤ Y)))]
        with z hz
      exact hf z ⟨hz.1.le, hz.2⟩
  have hf0 : f 0 = 0 := by rw [hf 0 ⟨le_rfl, hY⟩]; simp
  have hT : Tendsto (fun y ↦ √y) (𝓝[≥] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hder0 : HasDerivWithinAt f 0 (Ico 0 y₀) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h1 : Tendsto (fun y ↦ √y * q √y) (𝓝[≥] 0) (𝓝 0) := by
      have := hT.mul (hq.continuousAt.tendsto.comp hT)
      simpa using this
    refine (h1.mono_left (nhdsWithin_mono 0 (diff_subset.trans Ico_subset_Ici_self))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
    rw [slope_def_field, hf0, hf y ⟨hy0.le, by linarith [hy.1.2]⟩, sub_zero, sub_zero]
    have h2 : √y ^ 2 = y := Real.sq_sqrt hy0.le
    rw [eq_div_iff hy0.ne']
    linear_combination (-(√y * q √y)) * h2
  have hu0 : u 0 = 0 := by simp [hu]
  have hall : ∀ y ∈ Ico 0 y₀, HasDerivWithinAt f (u y) (Ico 0 y₀) y := by
    intro y hy
    rcases hy.1.eq_or_lt with h1 | h1
    · rw [← h1, hu0]; exact hder0
    · exact (hder y ⟨h1, hy.2⟩).hasDerivWithinAt
  have huc : ContinuousOn u (Ico 0 y₀) := by
    intro y hy
    have h1 : ContinuousAt (fun y ↦ r √y) y :=
      ContinuousAt.comp (f := fun y ↦ √y) (hA (hS y hy)).2.1.continuousAt
        Real.continuous_sqrt.continuousAt
    exact ((Real.continuous_sqrt.continuousAt.mul h1).div_const 2).continuousWithinAt
  have hC1 : ContDiffOn ℝ 1 f (Ico 0 y₀) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 y₀)]
    refine ⟨fun y hy ↦ (hall y hy).differentiableWithinAt, huc.congr fun y hy ↦ ?_⟩
    exact (hall y hy).derivWithin (uniqueDiffOn_Ico 0 y₀ y hy)
  have hanf : ∀ y ∈ Ioo 0 y₀, AnalyticAt ℝ f y := by
    intro y hy
    have h1 : AnalyticAt ℝ (fun y ↦ √y) y := (Real.contDiffAt_sqrt hy.1.ne').analyticAt
    have h2 : AnalyticAt ℝ (fun y ↦ √y ^ 3 * q √y) y :=
      (h1.pow 3).mul (AnalyticAt.fun_comp (hA (hS y ⟨hy.1.le, hy.2⟩)).1 h1)
    refine h2.congr ?_
    filter_upwards [Ioo_mem_nhds hy.1 (hy.2.trans_le (l1.trans (by linarith : Y / 2 ≤ Y)))]
      with z hz
    exact (hf z ⟨hz.1.le, hz.2⟩).symm
  set K := ‖r 0‖ + 1 + (‖deriv r 0‖ + 1) with hK
  have hd2 : ∀ y ∈ Ioo 0 y₀, |deriv (deriv f) y| ≤ K / y := by
    intro y hy
    have hs : 0 < √y := Real.sqrt_pos.2 hy.1
    have hs1 : √y ≤ 1 := Real.sqrt_le_one.2 (by linarith [hy.2])
    have hs2 : √y ^ 2 = y := Real.sq_sqrt hy.1.le
    obtain ⟨-, a1, a2, a3⟩ := hA (hS y ⟨hy.1.le, hy.2⟩)
    have h1 : deriv f =ᶠ[𝓝 y] u := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact (hder z hz).deriv
    have h2 : HasDerivAt (fun S : ℝ ↦ S * r S / 2) ((r √y + √y * deriv r √y) / 2) √y := by
      refine (((hasDerivAt_id' √y).fun_mul a1.differentiableAt.hasDerivAt).div_const 2).congr_deriv ?_
      ring
    have h3 := (h2.comp y (Real.hasDerivAt_sqrt hy.1.ne')).deriv
    have h4 : deriv (deriv f) y = (r √y + √y * deriv r √y) / 2 * (1 / (2 * √y)) := by
      rw [h1.deriv_eq]; exact h3
    have a2 : |r √y| < ‖r 0‖ + 1 := a2
    have a3 : |deriv r √y| < ‖deriv r 0‖ + 1 := a3
    have h5 : |r √y + √y * deriv r √y| ≤ K := by
      refine (abs_add_le _ _).trans (add_le_add a2.le ?_)
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans a3.le
    have hK0 : 0 ≤ K := (abs_nonneg _).trans h5
    rw [h4, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 / (2 * √y)), abs_two,
      le_div_iff₀ hy.1]
    calc |r √y + √y * deriv r √y| / 2 * (1 / (2 * √y)) * y
        = |r √y + √y * deriv r √y| * (√y / 4) := by
          have h6 : 1 / (2 * √y) * y = √y / 2 := by
            rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
            linear_combination (-2) * hs2
          linear_combination (|r √y + √y * deriv r √y| / 2) * h6
      _ ≤ K * 1 := by gcongr; linarith
      _ = K := mul_one K
  refine ⟨y₀, ⟨hy₀0, by linarith⟩, K, fun y₁ hy₁ ↦ ?_⟩
  have hs1 : Ico 0 y₁ ⊆ Ico 0 y₀ := Ico_subset_Ico_right hy₁.2
  have hs2 : Ioo 0 y₁ ⊆ Ioo 0 y₀ := Ioo_subset_Ioo_right hy₁.2
  exact ⟨hC1.mono hs1, hf0, hder0.mono hs1, fun y hy ↦ hanf y (hs2 hy), fun y hy ↦ hd2 y (hs2 hy)⟩

end AKMW.Geometry

end
