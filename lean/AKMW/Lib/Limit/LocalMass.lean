module

public import AKMW.Lib.Growth.Along

/-!
# Convergence of the local masses (1223-1229)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

/-- Convergence in `[0, ∞]` from two inequalities with an additive error. -/
theorem tendsto_of_forall_le_add {u : ℕ → ℝ≥0∞} {T : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, u i ≤ T + ε ∧ T ≤ u i + ε) :
    Tendsto u atTop (𝓝 T) := by
  by_cases hT : T = ⊤
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h 1 one_pos] with i hi
    rw [hT, top_le_iff, ENNReal.add_eq_top] at hi
    rw [hT, hi.2.resolve_right ENNReal.one_ne_top]
  · refine (ENNReal.tendsto_nhds hT).2 fun ε hε ↦ ?_
    filter_upwards [h ε hε] with i hi
    exact ⟨tsub_le_iff_right.2 hi.2, hi.1⟩

/-- (1226-1227) on one compact set: if `F_i → f` locally uniformly, `W_i → m` in `L¹(K)` and the
`W_i` are bounded a.e. on `K`, then `∫_K |F_i|² W_i → ∫_K |f|² m`. -/
theorem tendsto_setLIntegral_sq {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {W : ℕ → ℂ → ℝ≥0∞} {m : ℂ → ℝ}
    (hF : ∀ i, Continuous (F i)) (h : TendstoLocallyUniformly F f atTop) {K : Set ℂ}
    (hK : IsCompact K)
    (hL : Tendsto (fun i ↦ ∫⁻ z in K, ‖(W i z).toReal - m z‖ₑ ∂area) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop, AEStronglyMeasurable (fun z ↦ (W i z).toReal - m z) (area.restrict K))
    {B : ℝ} (hB : ∀ᶠ i in atTop, ∀ᵐ z ∂area.restrict K, W i z ≤ ENNReal.ofReal B) :
    Tendsto (fun i ↦ ∫⁻ z in K, ‖F i z‖ₑ ^ 2 * W i z ∂area) atTop
      (𝓝 (∫⁻ z in K, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) ∂area)) := by
  have hfc : Continuous f := h.continuous (Frequently.of_forall hF)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  have hAt : area K ≠ ⊤ := hK.measure_lt_top.ne
  set A' : ℝ := |A| with hA'
  have hA0 : 0 ≤ A' := abs_nonneg A
  have hA2 : ∀ z ∈ K, ‖f z‖ ≤ A' := fun z hz ↦ (hA z hz).trans (le_abs_self A)
  refine tendsto_of_forall_le_add fun ε hε ↦ ?_
  -- the constants
  have k1 : Tendsto (fun i : ℕ ↦
      ENNReal.ofReal ((2 * A' + 1) * (1 / ((i : ℝ) + 1)) * |B|) * area K) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := area K) (ENNReal.tendsto_ofReal
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * A' + 1)).mul_const |B|))
      (Or.inr hAt)
    simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero] using this
  obtain ⟨k, hk⟩ := (k1.eventually_le_const (ENNReal.half_pos hε.ne')).exists
  set t : ℝ := 1 / ((k : ℝ) + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have k2 : Tendsto (fun i ↦ ENNReal.ofReal (A' ^ 2) *
      ∫⁻ z in K, ‖(W i z).toReal - m z‖ₑ ∂area) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (A' ^ 2)) hL
      (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 h K hK) t ht0, hm, hB,
    k2.eventually_le_const (ENNReal.half_pos hε.ne')] with i hi hmi hBi hLi
  set e : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (A' ^ 2) * ‖(W i z).toReal - m z‖ₑ +
    ENNReal.ofReal ((2 * A' + 1) * t * |B|) with he
  have hem : AEMeasurable e (area.restrict K) := (hmi.eNorm.const_mul _).add_const _
  have hei : ∫⁻ z in K, e z ∂area ≤ ε := by
    rw [he, lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const]
    exact (add_le_add hLi hk).trans_eq (ENNReal.add_halves ε)
  have hpt : ∀ᵐ z ∂area.restrict K,
      ‖F i z‖ₑ ^ 2 * W i z ≤ ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) + e z ∧
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) ≤ ‖F i z‖ₑ ^ 2 * W i z + e z := by
    filter_upwards [hBi, ae_restrict_mem hK.measurableSet] with z hz hzK
    have hWt : W i z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (W i z).toReal := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by rw [hw]; exact ENNReal.toReal_nonneg
    have hwB : w ≤ |B| := by
      rw [hw]
      exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg B)
        (hz.trans (ENNReal.ofReal_le_ofReal (le_abs_self B)))
    have hWw : W i z = ENNReal.ofReal w := by rw [hw]; exact (ENNReal.ofReal_toReal hWt).symm
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max (m z) 0 := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
    have hmx : ENNReal.ofReal (m z) = ENNReal.ofReal x := by
      rw [hx]
      rcases le_total (m z) 0 with h0 | h0
      · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
      · rw [max_eq_left h0]
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ‖w - m z‖ := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by rw [hd]; exact norm_nonneg _
    have hdx : |w - x| ≤ d := by
      rw [hd, Real.norm_eq_abs, hx]
      have := abs_max_sub_max_le_abs w (m z) 0
      rwa [max_eq_left hw0] at this
    have hed : e z = ENNReal.ofReal (A' ^ 2 * d + (2 * A' + 1) * t * |B|) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (sq_nonneg A'),
        hd, ofReal_norm, hw]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖f z‖ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ‖F i z‖ := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; exact norm_nonneg _
    have hv0 : 0 ≤ v := by rw [hv]; exact norm_nonneg _
    have huA : u ≤ A' := by rw [hu]; exact hA2 z hzK
    have huv : |u - v| ≤ t := by
      have h3 := (hi z hzK).le
      rw [dist_eq_norm] at h3
      rw [hu, hv]
      exact (abs_norm_sub_norm_le _ _).trans h3
    have huv2 : |u ^ 2 - v ^ 2| ≤ (2 * A' + 1) * t := by
      have e1 : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      have e2 : u + v ≤ 2 * A' + 1 := by linarith [(abs_le.1 huv).1]
      rw [e1, abs_mul, abs_of_nonneg (add_nonneg hu0 hv0), mul_comm]
      gcongr
    have hmain : |v ^ 2 * w - u ^ 2 * x| ≤ A' ^ 2 * d + (2 * A' + 1) * t * |B| := by
      have e1 : v ^ 2 * w - u ^ 2 * x = u ^ 2 * (w - x) - (u ^ 2 - v ^ 2) * w := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sq_nonneg u)]
      gcongr
    have hd1 : 0 ≤ A' ^ 2 * d + (2 * A' + 1) * t * |B| := by positivity
    rw [hed, hWw, hmx, ← ofReal_norm, ← ofReal_norm, ← hu, ← hv, ← ENNReal.ofReal_pow hu0,
      ← ENNReal.ofReal_pow hv0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hd1,
      ← ENNReal.ofReal_add (by positivity) hd1]
    have h4 := abs_le.1 hmain
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [h4.2]),
      ENNReal.ofReal_le_ofReal (by linarith [h4.1])⟩
  constructor
  · calc _ ≤ ∫⁻ z in K, (‖f z‖ₑ ^ 2 * ENNReal.ofReal (m z) + e z) ∂area :=
          lintegral_mono_ae (hpt.mono fun z hz ↦ hz.1)
      _ = _ := lintegral_add_right' _ hem
      _ ≤ _ := add_le_add le_rfl hei
  · calc _ ≤ ∫⁻ z in K, (‖F i z‖ₑ ^ 2 * W i z + e z) ∂area :=
          lintegral_mono_ae (hpt.mono fun z hz ↦ hz.2)
      _ = _ := lintegral_add_right' _ hem
      _ ≤ _ := add_le_add le_rfl hei

theorem restrict_ball_eq (R : ℝ) :
    area.restrict (ball (0 : ℂ) R) = area.restrict (closedBall 0 R) := by
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
  · refine measure_mono_null (fun z hz ↦ ?_) (Measure.addHaar_sphere area (0 : ℂ) R)
    exact mem_sphere.2 (le_antisymm (mem_closedBall.1 hz.1) (not_lt.1 hz.2))

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- (1223-1228), along particle numbers `n j → ∞`: if `f_N → f` locally uniformly along a
subsequence, then along this subsequence `∫_{B_R} |f|² m_λ = lim ∫_{B_R} |f_N|² M_N ≤ 1`. -/
theorem tendsto_local_mass_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞} (hfree : FreeSetting Q σ D ∨ ∀ j, lam j = ⊤)
    (hlam : Tendsto lam atTop (𝓝 lamInf)) {P : ℕ → Polynomial ℂ} (hdeg : ∀ j, (P j).degree < n j)
    (hP : ∀ j, ∫⁻ Z, ‖(P j).eval Z‖ₑ ^ 2 * weight Q σ D (n j) (lam j) Z ∂area ≤ 1)
    {m : ℕ → ℕ} (hm : StrictMono m) {f : ℂ → ℂ}
    (hf : TendstoLocallyUniformly (fun i ↦ pull Q (n (m i)) (a (m i))
      (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i))) f atTop) (R : ℝ) :
    (∀ i, ∫⁻ z in ball 0 R, ‖pull Q (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i)))
        (θ (m i)) (P (m i)) z‖ₑ ^ 2 * MN Q (weight Q σ D (n (m i)) (lam (m i))) (n (m i)) (a (m i))
          (scale (fieldLap Q p) (n (m i))) (θ (m i)) z ∂area ≤ 1) ∧
      Tendsto (fun i ↦ ∫⁻ z in ball 0 R, ‖pull Q (n (m i)) (a (m i))
        (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i)) z‖ₑ ^ 2 *
          MN Q (weight Q σ D (n (m i)) (lam (m i))) (n (m i)) (a (m i))
            (scale (fieldLap Q p) (n (m i))) (θ (m i)) z ∂area) atTop
        (𝓝 (∫⁻ z in ball 0 R, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lamInf z) ∂area)) := by
  have hset' : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤) := by
    rcases hset with h | h
    · exact .inl h
    · exact hfree.imp id fun h1 ↦ ⟨h, h1⟩
  obtain ⟨-, hL1, hint, -, hB⟩ := limit_potential_along hset' hp hc hn ha θ hS harea hlam
  have hmt := hm.tendsto_atTop
  constructor
  · intro i
    refine (setLIntegral_le_lintegral _ _).trans ?_
    by_cases hN : 0 < n (m i)
    · rw [(pull_isometry (σ := σ) (weight Q σ D (n (m i)) (lam (m i))) (n (m i)) (a (m i))
        (scale_pos hc hN) (θ (m i)) (P (m i))).1]
      exact hP _
    · have h0 : P (m i) = 0 := by
        have h1 := hdeg (m i)
        rw [Nat.eq_zero_of_not_pos hN, Nat.cast_zero] at h1
        exact Polynomial.degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 h1)
      simp [h0, pull]
  · have hK := isCompact_closedBall (0 : ℂ) R
    obtain ⟨B, hB'⟩ := hB _ hK
    simp only [restrict_ball_eq]
    refine tendsto_setLIntegral_sq (W := fun i ↦ MN Q (weight Q σ D (n (m i)) (lam (m i)))
      (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i))) (θ (m i)))
      (fun i ↦ (Growth.differentiable_pull _ _ _ _ _).continuous) hf hK ((hL1 _ hK).comp hmt) ?_
      (hmt.eventually hB')
    filter_upwards [hmt.eventually (hint _ hK).1] with i hi
    exact (hi.sub (hint _ hK).2).aestronglyMeasurable

end AKMW.Limit

end
