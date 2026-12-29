module

public import AKMW.Lib.Limit.MNFormula

/-!
# Convergence of the weights `M_N` (1052-1074)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ} {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}

/-- Locally uniform convergence to a continuous limit is continuous convergence. -/
theorem locallyUniform_iff {F : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hg : Continuous g) :
    TendstoLocallyUniformly F g atTop ↔
      ∀ x, Tendsto (fun y : ℕ × ℂ ↦ F y.1 y.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun x ↦ ?_
  have h1 : Tendsto (fun y : ℕ × ℂ ↦ g y.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) :=
    (hg.tendsto x).comp tendsto_snd
  constructor
  · intro h
    exact (tendsto_iff_of_dist (tendsto_uniformity_iff_dist_tendsto_zero.1 h)).1 h1
  · intro h
    refine tendsto_uniformity_iff_dist_tendsto_zero.2 ?_
    simpa using h1.dist h

theorem mLim_eq_exp (S : Set ℝ) (hl : lamInf ≠ ⊤) (z : ℂ) :
    mLim S lamInf z = Real.exp (-PsiLim S z - lamInf.toReal * (‖z‖ ^ 2 - PsiLim S z)) := by
  rw [mLim, if_neg hl, PsiLim]; congr 1; ring

theorem continuous_mLim (S : Set ℝ) (hl : lamInf ≠ ⊤) : Continuous (mLim S lamInf) := by
  rw [show mLim S lamInf = _ from funext (mLim_eq_exp S hl)]
  have := continuous_PsiLim S
  fun_prop

/-- The case `λ < ∞` (1052-1058): locally uniform convergence. -/
theorem SeqData.MN_tendsto_fin (H : SeqData Q σ D p c U n a θ S)
    (hlam : Tendsto lam atTop (𝓝 lamInf)) (hl : lamInf ≠ ⊤) :
    TendstoLocallyUniformly (fun j z ↦
      (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z).toReal)
      (mLim S lamInf) atTop := by
  have hr : Tendsto (fun j ↦ (lam j).toReal) atTop (𝓝 lamInf.toReal) :=
    (ENNReal.tendsto_toReal hl).comp hlam
  have hsq : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 := by fun_prop
  rw [locallyUniform_iff (continuous_mLim S hl)]
  intro x
  have h1 := (locallyUniform_iff (continuous_PsiLim S)).1 H.PsiN_tendsto x
  have h2 := (locallyUniform_iff hsq).1 H.VN_tendsto x
  have h3 : Tendsto (fun y : ℕ × ℂ ↦ (lam y.1).toReal) (atTop ×ˢ 𝓝 x) (𝓝 lamInf.toReal) :=
    hr.comp tendsto_fst
  have h4 := (Real.continuous_exp.tendsto _).comp (h1.neg.sub (h3.mul (h2.sub h1)))
  rw [mLim_eq_exp S hl]
  refine h4.congr' ?_
  have e1 : ∀ᶠ y : ℕ × ℂ in atTop ×ˢ 𝓝 x, lam y.1 ≠ ⊤ ∧
      ∀ z, ‖z‖ ≤ ‖x‖ + 1 → chart (a y.1) (scale c (n y.1)) (θ y.1) z ∈ U :=
    tendsto_fst.eventually ((hlam.eventually_ne hl).and
      ((H.eventually_mem (‖x‖ + 1)).mono fun j hj ↦ hj.2))
  have e2 : ∀ᶠ y : ℕ × ℂ in atTop ×ˢ 𝓝 x, ‖y.2‖ ≤ ‖x‖ + 1 :=
    tendsto_snd.eventually ((continuous_norm.tendsto x).eventually_le_const (by linarith))
  filter_upwards [e1, e2] with y hy hy'
  rw [H.near.MN_fin (hy.2 _ hy') hy.1, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rfl

theorem exists_abs_PsiLim_le (S : Set ℝ) (R : ℝ) : ∃ B, ∀ z : ℂ, ‖z‖ ≤ R → |PsiLim S z| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (continuous_PsiLim S).continuousOn
  exact ⟨B, fun z hz ↦ hB z (mem_closedBall_zero_iff.2 hz)⟩

/-- The potentials are bounded on discs uniformly in `j` (1026-1028). -/
theorem SeqData.exists_abs_PsiN_le (H : SeqData Q σ D p c U n a θ S) (R : ℝ) :
    ∃ B, ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ R →
      |PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z| ≤ B := by
  obtain ⟨B, hB⟩ := exists_abs_PsiLim_le S R
  refine ⟨B + 1, ?_⟩
  filter_upwards [uniform_of_locallyUniform H.PsiN_tendsto R one_pos] with j hj z hz
  have h1 := hj z hz
  have h2 := hB z hz
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The `M_N` are essentially bounded on compact sets, uniformly in `j`. -/
theorem SeqData.exists_MN_le (H : SeqData Q σ D p c U n a θ S)
    (hle : (∀ᵐ Z ∂AKMW.area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ ∀ j, lam j = ⊤) (R : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ j in atTop, ∀ᵐ z ∂AKMW.area, ‖z‖ ≤ R →
      MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z ≤
        ENNReal.ofReal B ∧ Real.exp (-PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z) ≤ B := by
  obtain ⟨B, hB⟩ := H.exists_abs_PsiN_le R
  refine ⟨max 1 (Real.exp B), le_max_left _ _, ?_⟩
  filter_upwards [hB, H.eventually_mem R] with j h1 h2
  have h3 : ∀ z, ‖z‖ ≤ R → Real.exp (-PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z) ≤
      max 1 (Real.exp B) := fun z hzR ↦ le_max_of_le_right (Real.exp_le_exp.2 (by
    have := (abs_le.1 (h1 z hzR)).1
    linarith))
  filter_upwards [H.near.MN_le (lam := lam j) h2.1 (a j) (θ j) (hle.imp id fun h ↦ h j)] with z hz hzR
  exact ⟨(hz (h2.2 z hzR)).trans (ENNReal.ofReal_le_ofReal (h3 z hzR)), h3 z hzR⟩

theorem integrableOn_mLim (hS : IsStripInterval S) {C : Set ℂ} (hC : IsCompact C) :
    IntegrableOn (mLim S lamInf) C AKMW.area := by
  by_cases hl : lamInf = ⊤
  · have : mLim S lamInf = (AKMW.strip S).indicator fun z ↦ Real.exp (-‖z‖ ^ 2) := by
      ext z; rw [mLim, if_pos hl]
    rw [this]
    have h : Continuous fun z : ℂ ↦ Real.exp (-‖z‖ ^ 2) := by fun_prop
    exact (h.continuousOn.integrableOn_compact hC).indicator (measurableSet_strip hS)
  · exact (continuous_mLim S hl).continuousOn.integrableOn_compact hC

theorem SeqData.integrableOn_MN (H : SeqData Q σ D p c U n a θ S)
    (hle : (∀ᵐ Z ∂AKMW.area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ ∀ j, lam j = ⊤)
    {C : Set ℂ} (hC : IsCompact C) :
    ∀ᶠ j in atTop, IntegrableOn (fun z ↦
      (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z).toReal) C
        AKMW.area := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨B, hB1, hB⟩ := H.exists_MN_le hle R
  filter_upwards [hB, H.eventually_mem R] with j h1 h2
  have hB' : IntegrableOn (fun _ : ℂ ↦ B) C AKMW.area := integrableOn_const hC.measure_lt_top.ne
  refine Integrable.mono' hB' (H.near.aestronglyMeasurable_MN hC fun z hz ↦ h2.2 z (hR z hz)) ?_
  · filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hC.measurableSet] with z hz hzC
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hz (hR z hzC)).1

/-- The integral of `e^{-2 K d_I²}` off the strip tends to zero (1064-1072). -/
theorem tendsto_lintegral_exp_dI (hS : IsStripInterval S) {C : Set ℂ} (hC : IsCompact C) :
    Tendsto (fun K : ℕ ↦ ∫⁻ z in C, (AKMW.strip S)ᶜ.indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (-(2 * K * dI S z.re ^ 2)))) z ∂AKMW.area) atTop (𝓝 0) := by
  have hd : Continuous fun z : ℂ ↦ dI S z.re := (continuous_dI S).comp continuous_re
  have h := tendsto_lintegral_of_dominated_convergence (μ := AKMW.area.restrict C)
    (F := fun (K : ℕ) ↦ (AKMW.strip S)ᶜ.indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (-(2 * K * dI S z.re ^ 2))))) (f := fun _ ↦ 0)
    (fun _ ↦ 1) (fun K ↦ ?_) (fun K ↦ Eventually.of_forall fun z ↦ ?_) ?_
    (Eventually.of_forall fun z ↦ ?_)
  · simpa using h
  · refine Measurable.indicator ?_ (measurableSet_strip hS).compl
    exact (by fun_prop : Continuous fun z : ℂ ↦
      Real.exp (-(2 * K * dI S z.re ^ 2))).measurable.ennreal_ofReal
  · by_cases hz : z ∈ (AKMW.strip S)ᶜ
    swap
    · rw [indicator_of_notMem hz]; exact zero_le
    rw [indicator_of_mem hz, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ 2 * (K : ℝ) * dI S z.re ^ 2 := by positivity
    linarith
  · simpa using hC.measure_lt_top.ne
  · by_cases hz : z ∈ AKMW.strip S
    · have : z ∉ (AKMW.strip S)ᶜ := fun h ↦ h hz
      simp only [indicator_of_notMem this]; exact tendsto_const_nhds
    · have hz' : z ∈ (AKMW.strip S)ᶜ := hz
      simp only [indicator_of_mem hz']
      have hpos : 0 < dI S z.re := (hS.closed.notMem_iff_infDist_pos
        (hS.interior.mono interior_subset)).1 hz
      have h1 : Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) * dI S z.re ^ 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const (by positivity)
      have h2 := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)
      simpa using h2

/-- The case `λ = ∞` (1059-1074): convergence in `L¹_loc`. -/
theorem SeqData.MN_tendsto_top (H : SeqData Q σ D p c U n a θ S)
    (hle : (∀ᵐ Z ∂AKMW.area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ ∀ j, lam j = ⊤)
    (hlam : Tendsto lam atTop (𝓝 ⊤)) {C : Set ℂ} (hC : IsCompact C) :
    Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) z).toReal -
        mLim S ⊤ z‖ₑ ∂AKMW.area) atTop (𝓝 0) := by
  obtain ⟨R, hR0, hR⟩ := hC.isBounded.exists_pos_norm_lt
  obtain ⟨B, hB1, hB⟩ := H.exists_MN_le hle R
  have hSm := measurableSet_strip H.strip
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  wlog hεt : ε ≠ ⊤ generalizing ε
  · push Not at hεt; rw [hεt]; exact Eventually.of_forall fun _ ↦ le_top
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  -- the constants
  have k1 : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (2 * B) * ∫⁻ z in C, (AKMW.strip S)ᶜ.indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (-(2 * K * dI S z.re ^ 2)))) z ∂AKMW.area) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * B))
      (tendsto_lintegral_exp_dI H.strip hC) (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨K, hK⟩ := (k1.eventually_le_const hε3).exists
  set A := AKMW.area C with hA
  have hAt : A ≠ ⊤ := hC.measure_lt_top.ne
  set δ' : ℝ≥0∞ := ε / 3 / (A + 1) with hδ'
  have hδ0 : 0 < δ' := ENNReal.div_pos hε3.ne' (by simp [hAt])
  have hδt : δ' ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hεt (by simp)) (by simp)
  have hδp : 0 < δ'.toReal := ENNReal.toReal_pos hδ0.ne' hδt
  set η : ℝ := Real.log 2 / (2 * (K + 1)) with hη
  have hη0 : 0 < η := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have k2 : Tendsto (fun j ↦ ENNReal.ofReal B * AKMW.area
      ((rescaledSet D (a j) (scale c (n j)) (θ j) ∆ AKMW.strip S) ∩ ball 0 R)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (H.area R) (Or.inr (ENNReal.ofReal_ne_top (r := B)))
  have hsq : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 := by fun_prop
  have k3 : TendstoLocallyUniformly (fun j z ↦
      Real.exp (-VN Q (n j) (a j) (scale c (n j)) (θ j) z)) (fun z ↦ Real.exp (-‖z‖ ^ 2)) atTop := by
    refine (locallyUniform_iff (by fun_prop)).2 fun x ↦ ?_
    exact (Real.continuous_exp.tendsto _).comp ((locallyUniform_iff hsq).1 H.VN_tendsto x).neg
  have k4 : ∀ᶠ j in atTop, ENNReal.ofReal K ≤ lam j :=
    hlam.eventually_const_le ENNReal.ofReal_lt_top
  filter_upwards [hB, H.eventually_mem R, k2.eventually_le_const hε3,
    uniform_of_locallyUniform k3 R hδp, k4, uniform_of_locallyUniform H.VN_tendsto R hη0,
    uniform_of_locallyUniform H.PsiN_tendsto R hη0] with j h1 h2 h3 h4 h5 h6 h7
  set E := rescaledSet D (a j) (scale c (n j)) (θ j) with hE
  have hEm : MeasurableSet E := (continuous_chart _ _ _).measurable H.near.measD
  have hTm : MeasurableSet (E ∆ AKMW.strip S) := hEm.symmDiff hSm
  set M := MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale c (n j)) (θ j) with hM
  set X : ℂ → ℝ≥0∞ := (AKMW.strip S)ᶜ.indicator
    (fun z ↦ ENNReal.ofReal (Real.exp (-(2 * K * dI S z.re ^ 2)))) with hX
  -- the pointwise bound
  have hpt : ∀ᵐ z ∂AKMW.area.restrict C, ‖(M z).toReal - mLim S ⊤ z‖ₑ ≤
      (E ∆ AKMW.strip S).indicator (fun _ ↦ ENNReal.ofReal B) z + δ' + ENNReal.ofReal (2 * B) * X z := by
    have hle' : ∀ᵐ z ∂AKMW.area, lam j ≠ ⊤ → chart (a j) (scale c (n j)) (θ j) z ∈ U →
        PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z ≤
          VN Q (n j) (a j) (scale c (n j)) (θ j) z := by
      rcases hle with h | h
      · filter_upwards [H.near.PsiN_le_VN h2.1 (a j) (θ j) h] with z hz _ using hz
      · exact Eventually.of_forall fun z hz ↦ absurd (h j) hz
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae hle',
      ae_restrict_of_ae (H.near.MN_eq_on h2.1 (a j) (θ j) (lam j)),
      ae_restrict_mem hC.measurableSet] with z g1 g2 g3 hzC
    have hzR := (hR z hzC).le
    have hU := h2.2 z hzR
    have hMB : (M z).toReal ≤ B := ENNReal.toReal_le_of_le_ofReal (by linarith) (g1 hzR).1
    have hM0 : 0 ≤ (M z).toReal := ENNReal.toReal_nonneg
    have hm : mLim S ⊤ z = (AKMW.strip S).indicator (fun z ↦ Real.exp (-‖z‖ ^ 2)) z := by
      rw [mLim, if_pos rfl]
    by_cases hT : z ∈ E ∆ AKMW.strip S
    · rw [indicator_of_mem hT, add_assoc]
      refine le_trans ?_ le_self_add
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have m0 : 0 ≤ mLim S ⊤ z := by rw [hm]; exact indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) z
      have m1 : mLim S ⊤ z ≤ 1 := by
        rw [hm]
        by_cases hS : z ∈ AKMW.strip S
        · rw [indicator_of_mem hS]
          have := sq_nonneg ‖z‖
          exact Real.exp_le_one_iff.2 (by linarith)
        · rw [indicator_of_notMem hS]; norm_num
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [indicator_of_notMem hT, zero_add]
      by_cases hS : z ∈ AKMW.strip S
      · have hzE : z ∈ E := by by_contra hcon; exact hT (Or.inr ⟨hS, hcon⟩)
        refine le_trans ?_ le_self_add
        rw [hM, g3 ⟨hzE, hU⟩, hm, indicator_of_mem hS, ENNReal.toReal_ofReal (Real.exp_nonneg _),
          ← ofReal_norm, ← ENNReal.ofReal_toReal hδt]
        exact ENNReal.ofReal_le_ofReal (h4 z hzR)
      · have hzE : z ∉ E := fun hcon ↦ hT (Or.inl ⟨hcon, hS⟩)
        have hS' : z ∈ (AKMW.strip S)ᶜ := hS
        rw [hm, indicator_of_notMem hS, sub_zero]
        by_cases hl : lam j = ⊤
        · rw [hM, hl, H.near.MN_top hU, indicator_of_notMem hzE]; simp
        · refine le_trans ?_ le_add_self
          rw [hM, H.near.MN_fin hU hl, ENNReal.toReal_ofReal (Real.exp_nonneg _), hX,
            indicator_of_mem hS', ← ENNReal.ofReal_mul (by linarith), ← ofReal_norm,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hKl : (K : ℝ) ≤ (lam j).toReal := by
            rw [← ENNReal.toReal_ofReal (Nat.cast_nonneg K)]
            exact ENNReal.toReal_mono hl h5
          have b1 := mul_le_mul_of_nonneg_right hKl (sub_nonneg.2 (g2 hl hU))
          have b2 := abs_le.1 (h6 z hzR)
          have b3 := abs_le.1 (h7 z hzR)
          have b4 : 2 * dI S z.re ^ 2 - 2 * η ≤ VN Q (n j) (a j) (scale c (n j)) (θ j) z -
              PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z := by
            have : PsiLim S z = ‖z‖ ^ 2 - 2 * dI S z.re ^ 2 := rfl
            rw [this] at b3
            linarith [b2.1, b3.2]
          have b5 := mul_le_mul_of_nonneg_left b4 (Nat.cast_nonneg (α := ℝ) K)
          have b6 : 2 * (K : ℝ) * η ≤ Real.log 2 := by
            have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have : η * (2 * ((K : ℝ) + 1)) = Real.log 2 := by rw [hη]; field_simp
            nlinarith [hη0]
          calc _ ≤ Real.exp (-PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z + (Real.log 2 +
                -(2 * K * dI S z.re ^ 2))) := Real.exp_le_exp.2 (by linarith)
            _ = Real.exp (-PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z) *
                (2 * Real.exp (-(2 * K * dI S z.re ^ 2))) := by
                rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos]
            _ ≤ B * (2 * Real.exp (-(2 * K * dI S z.re ^ 2))) := by
                gcongr; exact (g1 hzR).2
            _ = _ := by ring
  calc _ ≤ ∫⁻ z in C, ((E ∆ AKMW.strip S).indicator (fun _ ↦ ENNReal.ofReal B) z + δ' +
        ENNReal.ofReal (2 * B) * X z) ∂AKMW.area := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal B * AKMW.area ((E ∆ AKMW.strip S) ∩ ball 0 R) + δ' * A +
        ENNReal.ofReal (2 * B) * ∫⁻ z in C, X z ∂AKMW.area := by
        have m1 : Measurable ((E ∆ AKMW.strip S).indicator fun _ : ℂ ↦ ENNReal.ofReal B) :=
          measurable_const.indicator hTm
        have l1 := lintegral_add_left (μ := AKMW.area.restrict C) (m1.add_const δ')
          fun z ↦ ENNReal.ofReal (2 * B) * X z
        have l2 := lintegral_add_left (μ := AKMW.area.restrict C) m1 fun _ ↦ δ'
        rw [l1, l2,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
          lintegral_indicator hTm, Measure.restrict_restrict hTm, setLIntegral_const]
        gcongr
        exact fun z hz ↦ mem_ball_zero_iff.2 (hR z hz)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        calc δ' * A ≤ δ' * (A + 1) := by gcongr; exact le_self_add
          _ ≤ ε / 3 := by rw [mul_comm]; exact ENNReal.mul_div_le
    _ = ε := ENNReal.add_thirds ε

end AKMW.Limit

end
