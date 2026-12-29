module

public import AKMW.Lib.Limit.LimitPotential

/-!
# The weights `M_N` for infinite confinement (1060-1070)

The estimate on the strip, `∫_{S_I ∩ B_R} |M_N - e^{-V_N}| ≤ C_R |(S_I \ D_N) ∩ B_R| → 0`, the
lower bound `V_N - Ψ_N ≥ c_K` on compact subsets of the complement of the strip, and the two bounds
of `∫_K M_N` there.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ} {lam : ℕ → ℝ≥0∞}

/-- `|(S_I \ D_N) ∩ B_R| → 0`. -/
theorem SeqData.tendsto_area_strip_sdiff (H : SeqData Q σ D p c U n a θ S) (R : ℝ) :
    Tendsto (fun j ↦ AKMW.area ((AKMW.strip S \ rescaledSet D (a j) (scale c (n j)) (θ j)) ∩
      ball 0 R)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H.area R) (fun _ ↦ bot_le)
    fun _ ↦ measure_mono fun _ hz ↦ ⟨Or.inr hz.1, hz.2⟩

/-- `|D_N ∩ K| → 0` for a bounded set `K` which does not meet the strip. -/
theorem SeqData.tendsto_area_inter (H : SeqData Q σ D p c U n a θ S) {K : Set ℂ}
    (hK : IsCompact K) (hKS : Disjoint K (AKMW.strip S)) :
    Tendsto (fun j ↦ AKMW.area (rescaledSet D (a j) (scale c (n j)) (θ j) ∩ K)) atTop (𝓝 0) := by
  obtain ⟨R, -, hR⟩ := hK.isBounded.exists_pos_norm_lt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H.area R)
    (fun _ ↦ bot_le) fun _ ↦ measure_mono fun z hz ↦
      ⟨Or.inl ⟨hz.1, fun h ↦ hKS.le_bot ⟨hz.2, h⟩⟩, mem_ball_zero_iff.2 (hR z hz.2)⟩

/-- `e^{-V_N}` is at most `e` on discs for large `N`. -/
theorem SeqData.exp_neg_VN_le (H : SeqData Q σ D p c U n a θ S) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ R →
      Real.exp (-VN Q (n j) (a j) (scale c (n j)) (θ j) z) ≤ Real.exp 1 := by
  filter_upwards [uniform_of_locallyUniform H.VN_tendsto R one_pos] with j hj z hz
  have h1 := (abs_le.1 (hj z hz)).1
  have h2 : 0 ≤ ‖z‖ ^ 2 := by positivity
  exact Real.exp_le_exp.2 (by linarith)

/-- (1061-1064): the first inequality, for every sequence `λ_N`. -/
theorem SeqData.exists_strip_part_le (H : SeqData Q σ D p c U n a θ S)
    (hle : (∀ᵐ Z ∂AKMW.area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ ∀ j, lam j = ⊤) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      ∫⁻ z in AKMW.strip S ∩ ball 0 R,
        ‖(MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z).toReal -
          Real.exp (-VN Q (n j) (a j) (scale c (n j)) (θ j) z)‖ₑ ∂AKMW.area ≤
      ENNReal.ofReal C * AKMW.area
        ((AKMW.strip S \ rescaledSet D (a j) (scale c (n j)) (θ j)) ∩ ball 0 R) := by
  obtain ⟨B, hB1, hB⟩ := H.exists_MN_le hle R
  refine ⟨B + Real.exp 1, by positivity, ?_⟩
  filter_upwards [hB, H.exp_neg_VN_le R, H.eventually_mem R] with j h1 h2 h3
  set E := rescaledSet D (a j) (scale c (n j)) (θ j) with hE
  set M := MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) with hM
  have hEm : MeasurableSet E := (continuous_chart _ _ _).measurable H.near.measD
  have hSm := measurableSet_strip H.strip
  have hm : MeasurableSet ((AKMW.strip S \ E) ∩ ball 0 R) :=
    (hSm.diff hEm).inter measurableSet_ball
  have hpt : ∀ᵐ z ∂AKMW.area.restrict (AKMW.strip S ∩ ball 0 R),
      ‖(M z).toReal - Real.exp (-VN Q (n j) (a j) (scale c (n j)) (θ j) z)‖ₑ ≤
        ((AKMW.strip S \ E) ∩ ball 0 R).indicator (fun _ ↦ ENNReal.ofReal (B + Real.exp 1)) z := by
    filter_upwards [ae_restrict_of_ae h1,
      ae_restrict_of_ae (H.near.MN_eq_on h3.1 (a j) (θ j) (lam j)),
      ae_restrict_mem (hSm.inter measurableSet_ball)] with z g1 g2 hz
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz.2).le
    by_cases hzE : z ∈ E
    · rw [hM, g2 ⟨hzE, h3.2 z hzR⟩, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      simp
    · rw [indicator_of_mem (show z ∈ (AKMW.strip S \ E) ∩ ball 0 R from ⟨⟨hz.1, hzE⟩, hz.2⟩),
        ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (by linarith) (g1 hzR).1
      · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact h2 z hzR
  calc _ ≤ _ := lintegral_mono_ae hpt
    _ ≤ ∫⁻ z, ((AKMW.strip S \ E) ∩ ball 0 R).indicator
          (fun _ ↦ ENNReal.ofReal (B + Real.exp 1)) z ∂AKMW.area :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_indicator_const hm _

/-- (1065-1066): `V_N - Ψ_N ≥ c_K > 0` on a compact subset `K` of the complement of the strip. -/
theorem SeqData.exists_gap (H : SeqData Q σ D p c U n a θ S) {K : Set ℂ}
    (hK : IsCompact K) (hKS : Disjoint K (AKMW.strip S)) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ᶠ j in atTop, ∀ z ∈ K,
      cK ≤ VN Q (n j) (a j) (scale c (n j)) (θ j) z -
        PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, Eventually.of_forall fun j z hz ↦ hz.elim⟩
  have hd : Continuous fun z : ℂ ↦ dI S z.re := (continuous_dI S).comp continuous_re
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
  set r := dI S x.re with hr
  have hr0 : 0 < r := (H.strip.closed.notMem_iff_infDist_pos
    (H.strip.interior.mono interior_subset)).1 fun h ↦ hKS.le_bot ⟨hx, h⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hr2 : 0 < r ^ 2 / 2 := by positivity
  refine ⟨r ^ 2, by positivity, ?_⟩
  filter_upwards [uniform_of_locallyUniform H.VN_tendsto R hr2,
    uniform_of_locallyUniform H.PsiN_tendsto R hr2] with j h1 h2 z hz
  have e1 := (abs_le.1 (h1 z (hR z hz))).1
  have e2 := (abs_le.1 (h2 z (hR z hz))).2
  have e3 : r ≤ dI S z.re := hmin hz
  have e4 : r ^ 2 ≤ dI S z.re ^ 2 := by gcongr
  have e5 : PsiLim S z = ‖z‖ ^ 2 - 2 * dI S z.re ^ 2 := rfl
  rw [e5] at e2
  linarith

/-- (1066-1068): with `c_K` as printed, `∫_K M_N ≤ C_K e^{-c_K λ_N}` if `λ_N < ∞` and
`∫_K M_N ≤ C_K |D_N ∩ K|` if `λ_N = ∞`, for all large `N`. -/
theorem SeqData.exists_off_strip_le (H : SeqData Q σ D p c U n a θ S) (lam : ℕ → ℝ≥0∞) {K : Set ℂ}
    (hK : IsCompact K) (hKS : Disjoint K (AKMW.strip S)) :
    ∃ cK : ℝ, 0 < cK ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      (∀ z ∈ K, cK ≤ VN Q (n j) (a j) (scale c (n j)) (θ j) z -
        PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z) ∧
      (lam j ≠ ⊤ →
        ∫⁻ z in K, MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z ∂AKMW.area ≤
          ENNReal.ofReal (C * Real.exp (-(cK * (lam j).toReal)))) ∧
      (lam j = ⊤ →
        ∫⁻ z in K, MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z ∂AKMW.area ≤
          ENNReal.ofReal C * AKMW.area (rescaledSet D (a j) (scale c (n j)) (θ j) ∩ K)) := by
  obtain ⟨cK, hcK, hgap⟩ := H.exists_gap hK hKS
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := H.exists_abs_PsiN_le R
  have hKt : AKMW.area K ≠ ⊤ := hK.measure_lt_top.ne
  set A := (AKMW.area K).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨cK, hcK, Real.exp B * A + Real.exp 1, by positivity, ?_⟩
  filter_upwards [hgap, hB, H.exp_neg_VN_le R, H.eventually_mem R] with j h1 h2 h3 h4
  refine ⟨h1, fun hl ↦ ?_, fun hl ↦ ?_⟩
  · calc _ ≤ ∫⁻ _ in K, ENNReal.ofReal (Real.exp B * Real.exp (-(cK * (lam j).toReal))) ∂AKMW.area := by
          refine setLIntegral_mono' hK.measurableSet fun z hz ↦ ?_
          have hzR := hR z hz
          rw [H.near.MN_fin (h4.2 z hzR) hl, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have e1 := (abs_le.1 (h2 z hzR)).1
          have e2 := mul_le_mul_of_nonneg_left (h1 z hz) (ENNReal.toReal_nonneg (a := lam j))
          linarith
      _ = ENNReal.ofReal (Real.exp B * A * Real.exp (-(cK * (lam j).toReal))) := by
          rw [setLIntegral_const, ← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
          linarith [Real.exp_pos 1]
  · set E := rescaledSet D (a j) (scale c (n j)) (θ j) with hE
    have hEm : MeasurableSet E := (continuous_chart _ _ _).measurable H.near.measD
    calc _ ≤ ∫⁻ z in K, E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp 1)) z ∂AKMW.area := by
          refine setLIntegral_mono' hK.measurableSet fun z hz ↦ ?_
          have hzR := hR z hz
          rw [hl, H.near.MN_top (h4.2 z hzR)]
          by_cases hzE : z ∈ E
          · rw [indicator_of_mem hzE, indicator_of_mem hzE]
            exact ENNReal.ofReal_le_ofReal (h3 z hzR)
          · rw [indicator_of_notMem hzE]; exact bot_le
      _ = ENNReal.ofReal (Real.exp 1) * AKMW.area (E ∩ K) := by
          rw [lintegral_indicator_const hEm, Measure.restrict_apply hEm]
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have : 0 ≤ Real.exp B * A := by positivity
          linarith

/-- `e^{-c λ_i} → 0` for finite `λ_i → ∞`. -/
theorem tendsto_exp_neg_toReal {l : ℕ → ℝ≥0∞} (hl : Tendsto l atTop (𝓝 ⊤)) (hf : ∀ i, l i ≠ ⊤)
    {cK : ℝ} (hcK : 0 < cK) (C : ℝ) :
    Tendsto (fun i ↦ C * Real.exp (-(cK * (l i).toReal))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i ↦ (l i).toReal) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hl.eventually_const_le (ENNReal.ofReal_lt_top (r := b))] with i hi
    exact (ENNReal.ofReal_le_iff_le_toReal (hf i)).1 hi
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hcK)).const_mul C
  simpa using h2

/-- (1060-1070) in the setting of the lemma, for `λ_N → ∞`, along particle numbers `n j → ∞`. On
the strip: the display (1061-1064). On a compact set `K ⊆ S_I^c`: the gap `c_K`, the two bounds of
`∫_K M_N`, and the convergence to zero of both bounds along the subsequences on which `λ_N` is
finite, respectively infinite; hence `∫_K M_N → 0`. -/
theorem infinite_confinement_along {lam : ℕ → ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hlam : Tendsto lam atTop (𝓝 ⊤)) :
    let E : ℕ → Set ℂ := fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let V : ℕ → ℂ → ℝ := fun j ↦ VN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let Ψ : ℕ → ℂ → ℝ := fun j ↦ PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let M : ℕ → ℂ → ℝ≥0∞ := fun j ↦
      MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    (∀ R : ℝ, (∃ C : ℝ, ∀ᶠ j in atTop,
        ∫⁻ z in strip S ∩ ball 0 R, ‖(M j z).toReal - Real.exp (-V j z)‖ₑ ∂area ≤
          ENNReal.ofReal C * area ((strip S \ E j) ∩ ball 0 R)) ∧
      Tendsto (fun j ↦ area ((strip S \ E j) ∩ ball 0 R)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫⁻ z in strip S ∩ ball 0 R, ‖(M j z).toReal - Real.exp (-V j z)‖ₑ ∂area)
        atTop (𝓝 0)) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ (strip S)ᶜ →
      (∃ cK : ℝ, 0 < cK ∧ ∃ C : ℝ,
        (∀ᶠ j in atTop, (∀ z ∈ K, cK ≤ V j z - Ψ j z) ∧
          (lam j ≠ ⊤ → ∫⁻ z in K, M j z ∂area ≤
            ENNReal.ofReal (C * Real.exp (-(cK * (lam j).toReal)))) ∧
          (lam j = ⊤ → ∫⁻ z in K, M j z ∂area ≤ ENNReal.ofReal C * area (E j ∩ K))) ∧
        (∀ m : ℕ → ℕ, StrictMono m → (∀ i, lam (m i) ≠ ⊤) →
          Tendsto (fun i ↦ C * Real.exp (-(cK * (lam (m i)).toReal))) atTop (𝓝 0)) ∧
        Tendsto (fun j ↦ ENNReal.ofReal C * area (E j ∩ K)) atTop (𝓝 0)) ∧
      Tendsto (fun j ↦ ∫⁻ z in K, M j z ∂area) atTop (𝓝 0) := by
  intro E V Ψ M
  have hset' : FreeSetting Q σ D ∨ LocalDroplet Q σ D := hset.imp id And.left
  obtain ⟨U, H⟩ := exists_seqData hset' (densityNear_of_setting hset' hp hc) hc hn ha θ hS harea
  have hle : (∀ᵐ Z ∂area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ ∀ j, lam j = ⊤ :=
    hset.imp (fun h ↦ ae_restrict_of_ae (ae_hatQ_le_of_free h)) And.right
  refine ⟨fun R ↦ ?_, fun K hK hKS ↦ ?_⟩
  · obtain ⟨C, -, hC⟩ := H.exists_strip_part_le hle R
    have h0 := H.tendsto_area_strip_sdiff R
    refine ⟨⟨C, hC⟩, h0, ?_⟩
    have h1 : Tendsto (fun j ↦ ENNReal.ofReal C * area ((strip S \ E j) ∩ ball 0 R)) atTop
        (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h0
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ bot_le) hC
  · have hdis : Disjoint K (strip S) := disjoint_left.2 fun z h1 h2 ↦ hKS h1 h2
    obtain ⟨cK, hcK, C, hC0, hC⟩ := H.exists_off_strip_le lam hK hdis
    have h0 : Tendsto (fun j ↦ ENNReal.ofReal C * area (E j ∩ K)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
        (H.tendsto_area_inter hK hdis) (Or.inr ENNReal.ofReal_ne_top)
    refine ⟨⟨cK, hcK, C, hC, fun m hm hf ↦
      tendsto_exp_neg_toReal (hlam.comp hm.tendsto_atTop) hf hcK C, h0⟩, ?_⟩
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h2 : ∀ᶠ j in atTop, lam j ≠ ⊤ →
        ENNReal.ofReal (C * Real.exp (-(cK * (lam j).toReal))) ≤ ε := by
      have h3 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (C * Real.exp (-(cK * x)))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hcK)).const_mul C)
        simpa using this
      obtain ⟨x, hx⟩ := eventually_atTop.1 (h3.eventually_le_const hε)
      filter_upwards [hlam.eventually_const_le (ENNReal.ofReal_lt_top (r := x))] with j hj hf
      exact hx _ ((ENNReal.ofReal_le_iff_le_toReal hf).1 hj)
    filter_upwards [hC, h2, h0.eventually_le_const hε] with j g1 g2 g3
    by_cases hl : lam j = ⊤
    · exact (g1.2.2 hl).trans g3
    · exact (g1.2.1 hl).trans (g2 hl)

end AKMW.Limit

end
