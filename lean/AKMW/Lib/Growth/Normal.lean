module

public import AKMW.Lib.Limit.Core
public import AKMW.Lib.Limit.Support
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Normal families and the passage to the limit (paper 1219-1230)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Growth

open AKMW.Limit

/-- Entire functions that are eventually bounded on each compact set have a locally uniformly
convergent subsequence (1220-1221). -/
theorem exists_subseq_tendsto {F : ℕ → ℂ → ℂ} (hF : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ‖F i z‖ ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ f : ℂ → ℂ,
      TendstoLocallyUniformly (fun i ↦ F (k i)) f atTop := by
  have h1 : TauCeti.IsLocallyBoundedOn F univ := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨C, hC⟩ := hb K hK
    obtain ⟨m, hm⟩ := eventually_atTop.1 hC
    choose B hB using fun i ↦ hK.exists_bound_of_continuousOn (hF i).continuous.continuousOn
    refine ⟨|C| + ∑ i ∈ Finset.range m, |B i|, fun i z hz ↦ ?_⟩
    have h0 : 0 ≤ ∑ i ∈ Finset.range m, |B i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rcases lt_or_ge i m with h | h
    · have h2 := Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 h)
      have h3 := (hB i z hz).trans (le_abs_self _)
      linarith [abs_nonneg C]
    · linarith [hm i h z hz, le_abs_self C]
  obtain ⟨k, g, hk, -, hg⟩ := TauCeti.montel isOpen_univ (fun i ↦ (hF i).differentiableOn) h1
  exact ⟨k, hk, g, tendstoLocallyUniformlyOn_univ.1 hg⟩

/-- A locally uniform limit of entire functions is entire. -/
theorem differentiable_of_tendsto {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ i, Differentiable ℂ (F i))
    (h : TendstoLocallyUniformly F f atTop) : Differentiable ℂ f := by
  rw [← differentiableOn_univ]
  exact (tendstoLocallyUniformlyOn_univ.2 h).differentiableOn
    (.of_forall fun i ↦ (hF i).differentiableOn) isOpen_univ

/-- (1223-1230) on one compact set: if `f_i → f` locally uniformly, `M_i → m` in `L¹(K)`, the
`M_i` are bounded, and `∫ |f_i|² M_i ≤ 1`, then `∫_K |f|² m ≤ 1`. -/
theorem lintegral_limit_le_one {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {W : ℕ → ℂ → ℝ≥0∞} {m : ℂ → ℝ}
    (hF : ∀ i, Continuous (F i)) (h : TendstoLocallyUniformly F f atTop) {K : Set ℂ}
    (hK : IsCompact K)
    (hL : Tendsto (fun i ↦ ∫⁻ z in K, ‖(W i z).toReal - m z‖ₑ ∂area) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop, AEStronglyMeasurable (fun z ↦ (W i z).toReal - m z) (area.restrict K))
    {B : ℝ} (hB : ∀ᶠ i in atTop, ∀ᵐ z ∂area.restrict K, W i z ≤ ENNReal.ofReal B)
    (h1 : ∀ i, ∫⁻ z, ‖F i z‖ₑ ^ 2 * W i z ∂area ≤ 1) :
    ∫⁻ z in K, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) ∂area ≤ 1 := by
  have hfc : Continuous f := h.continuous (Frequently.of_forall hF)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  have hAt : area K ≠ ⊤ := hK.measure_lt_top.ne
  set A' : ℝ := |A| with hA'
  have hA0 : 0 ≤ A' := abs_nonneg A
  have hA2 : ∀ z ∈ K, ‖f z‖ ≤ A' := fun z hz ↦ (hA z hz).trans (le_abs_self A)
  -- the bound with an error `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ i in atTop,
      ∫⁻ z in K, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) ∂area ≤
        1 + ENNReal.ofReal (A' ^ 2) * ∫⁻ z in K, ‖(W i z).toReal - m z‖ₑ ∂area +
          ENNReal.ofReal ((2 * A' + 1) * ε * |B|) * area K := by
    intro ε hε hε1
    have hu := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 h K hK) ε hε
    filter_upwards [hu, hm, hB] with i hi hmi hBi
    have hpt : ∀ᵐ z ∂area.restrict K, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) ≤
        ‖F i z‖ₑ ^ 2 * W i z + ENNReal.ofReal (A' ^ 2) * ‖(W i z).toReal - m z‖ₑ +
          ENNReal.ofReal ((2 * A' + 1) * ε * |B|) := by
      filter_upwards [hBi, ae_restrict_mem hK.measurableSet] with z hz hzK
      have hWt : W i z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
      set w : ℝ := (W i z).toReal with hw
      have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
      have hwB : w ≤ |B| := by
        refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg B) (hz.trans ?_)
        exact ENNReal.ofReal_le_ofReal (le_abs_self B)
      have hWw : W i z = ENNReal.ofReal w := (ENNReal.ofReal_toReal hWt).symm
      rw [hWw, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ‖f z‖ ≤ ‖F i z‖ + ε := by
        have h3 := hi z hzK
        rw [dist_eq_norm] at h3
        have h4 := norm_le_norm_add_norm_sub' (f z) (F i z)
        linarith
      have h5 := hA2 z hzK
      have h6 := norm_nonneg (f z)
      have h7 := norm_nonneg (F i z)
      have h8 : ‖f z‖ ^ 2 ≤ ‖F i z‖ ^ 2 + (2 * A' + 1) * ε := by
        rcases le_or_gt ‖f z‖ ‖F i z‖ with h9 | h9
        · have : ‖f z‖ ^ 2 ≤ ‖F i z‖ ^ 2 := by gcongr
          have : 0 ≤ (2 * A' + 1) * ε := by positivity
          linarith
        · have h10 : ‖f z‖ ^ 2 - ‖F i z‖ ^ 2 = (‖f z‖ - ‖F i z‖) * (‖f z‖ + ‖F i z‖) := by ring
          have h11 : (‖f z‖ - ‖F i z‖) * (‖f z‖ + ‖F i z‖) ≤ ε * (2 * A' + 1) := by
            apply mul_le_mul <;> linarith
          linarith
      have h12 : m z ≤ w + ‖w - m z‖ := by
        rw [Real.norm_eq_abs]; linarith [neg_abs_le (w - m z)]
      calc ‖f z‖ ^ 2 * m z ≤ ‖f z‖ ^ 2 * (w + ‖w - m z‖) := by gcongr
        _ = ‖f z‖ ^ 2 * w + ‖f z‖ ^ 2 * ‖w - m z‖ := by ring
        _ ≤ (‖F i z‖ ^ 2 + (2 * A' + 1) * ε) * w + A' ^ 2 * ‖w - m z‖ := by gcongr
        _ = ‖F i z‖ ^ 2 * w + A' ^ 2 * ‖w - m z‖ + (2 * A' + 1) * ε * w := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ _ := lintegral_mono_ae hpt
      _ = (∫⁻ z in K, ‖F i z‖ₑ ^ 2 * W i z ∂area) +
          ENNReal.ofReal (A' ^ 2) * (∫⁻ z in K, ‖(W i z).toReal - m z‖ₑ ∂area) +
            ENNReal.ofReal ((2 * A' + 1) * ε * |B|) * area K := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_add_right' _ (hmi.eNorm.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ _ := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans (h1 i)
  -- let `i → ∞`, then `ε → 0`
  have key2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ z in K, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) ∂area ≤
        1 + ENNReal.ofReal ((2 * A' + 1) * ε * |B|) * area K := by
    intro ε hε hε1
    have hlim : Tendsto (fun i ↦ 1 + ENNReal.ofReal (A' ^ 2) *
        ∫⁻ z in K, ‖(W i z).toReal - m z‖ₑ ∂area +
          ENNReal.ofReal ((2 * A' + 1) * ε * |B|) * area K) atTop
        (𝓝 (1 + ENNReal.ofReal (A' ^ 2) * 0 +
          ENNReal.ofReal ((2 * A' + 1) * ε * |B|) * area K)) :=
      (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hL
        (.inr ENNReal.ofReal_ne_top))).add tendsto_const_nhds
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto hlim (key ε hε hε1)
  have hlim2 : Tendsto (fun i : ℕ ↦
      1 + ENNReal.ofReal ((2 * A' + 1) * (1 / ((i : ℝ) + 1)) * |B|) * area K) atTop
      (𝓝 (1 + ENNReal.ofReal ((2 * A' + 1) * 0 * |B|) * area K)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (.inr hAt))
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _).mul_const _
  rw [mul_zero, zero_mul, ENNReal.ofReal_zero, zero_mul, add_zero] at hlim2
  refine ge_of_tendsto hlim2 (.of_forall fun i ↦ key2 _ (by positivity) ?_)
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Exhaustion of the plane by discs (1229). -/
theorem lintegral_le_of_closedBall {g : ℂ → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ R : ℕ, ∫⁻ z in closedBall 0 (R : ℝ), g z ∂area ≤ b) : ∫⁻ z, g z ∂area ≤ b := by
  have h1 : (⋃ R : ℕ, closedBall (0 : ℂ) (R : ℝ)) = univ := iUnion_closedBall_nat 0
  have h2 : Monotone fun R : ℕ ↦ closedBall (0 : ℂ) (R : ℝ) := fun R R' hR ↦
    closedBall_subset_closedBall (by exact_mod_cast hR)
  rw [← setLIntegral_univ, ← h1, setLIntegral_iUnion_of_directed _ h2.directed_le]
  exact iSup_le h

end AKMW.Growth

end
