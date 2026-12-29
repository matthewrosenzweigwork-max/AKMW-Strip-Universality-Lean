module

public import AKMW.Lib.Dbar.PlateArea
public import AKMW.Lib.Dbar.RadialMean
public import AKMW.Lib.Dbar.TransferCont
public import AKMW.Lib.Dbar.Degree
public import AKMW.Lib.Potential.PrintedPotential

/-!
# `Φ = Ψ_N + b_{N,R}` equals its subharmonic representative (1481, 1513-1516)

"Since `Ψ_N` is subharmonic and `b_{N,R}` is continuous, the averages of `Φ` over discs centered at any
`z` tend to `Φ(z)` as the radii tend to zero. Hence, `Φ` coincides everywhere with its subharmonic
representative." The averages of a locally bounded function with `Δ₀Φ ≥ 0` are nondecreasing in the
radius; so the submean inequality holds at every point, and `IsSubharmonic Φ`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Φ Ψ : ℂ → ℝ} {z : ℂ} {r r₁ r₂ ε y : ℝ}

/-- Continuous radial functions which tend to the indicator of the unit disc. -/
@[expose] noncomputable def cone (n : ℕ) (t : ℂ) : ℝ := min 1 (max 0 ((n + 1) * (1 - ‖t‖)))

theorem cone_eq_zero {n : ℕ} {t : ℂ} (ht : t ∉ ball (0 : ℂ) 1) : cone n t = 0 := by
  rw [mem_ball_zero_iff, not_lt] at ht
  have h : ((n : ℝ) + 1) * (1 - ‖t‖) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [cone, max_eq_left h, min_eq_right zero_le_one]

theorem cone_mem (n : ℕ) (t : ℂ) : 0 ≤ cone n t ∧ cone n t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem isRadial_cone (n : ℕ) : IsRadial (cone n) where
  cont := by unfold cone; fun_prop
  nonneg t := (cone_mem n t).1
  compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
    fun t ht ↦ by
      by_contra hcon
      exact ht (cone_eq_zero fun h ↦ hcon (ball_subset_closedBall h))
  radial s t h := by rw [cone, cone, h]

theorem tendsto_cone (t : ℂ) :
    Tendsto (fun n ↦ cone n t) atTop (𝓝 ((ball (0 : ℂ) 1).indicator 1 t)) := by
  by_cases ht : t ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem ht, Pi.one_apply]
    have h0 : 0 < 1 - ‖t‖ := by rw [mem_ball_zero_iff] at ht; linarith
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 - ‖t‖)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const h0
    refine tendsto_const_nhds.congr' ((h1.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    simp only [cone]
    rw [max_eq_right (by linarith), min_eq_left hn]
  · rw [indicator_of_notMem ht]
    simp only [cone_eq_zero ht]
    exact tendsto_const_nhds

theorem LocBdd.tendsto_radMean_cone (h : LocBdd Φ) (z : ℂ) (ε : ℝ) :
    Tendsto (fun n ↦ radMean (cone n) Φ z ε) atTop
      (𝓝 (∫ t in ball (0 : ℂ) 1, Φ (z - ε * t))) := by
  obtain ⟨C, hC⟩ := h.bdd _ ((isCompact_closedBall (0 : ℂ) 1).image
    (f := fun t : ℂ ↦ z - ε * t) (by fun_prop))
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence
    ((closedBall (0 : ℂ) 1).indicator fun _ ↦ C) (fun n ↦ ?_)
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (fun n ↦ .of_forall fun t ↦ ?_)
    (.of_forall fun t ↦ ?_)
  · exact ((isRadial_cone n).cont.measurable.mul (h.meas.comp (by fun_prop))).aestronglyMeasurable
  · by_cases ht : t ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem (ball_subset_closedBall ht), norm_mul,
        Real.norm_of_nonneg (cone_mem n t).1, Real.norm_eq_abs]
      have h1 := hC _ (mem_image_of_mem _ (ball_subset_closedBall ht))
      calc _ ≤ 1 * |Φ (z - ε * t)| := by gcongr; exact (cone_mem n t).2
        _ ≤ C := by rw [one_mul]; exact h1
    · rw [cone_eq_zero ht, zero_mul, norm_zero]
      refine indicator_nonneg (fun s hs ↦ ?_) t
      exact (abs_nonneg _).trans (hC _ (mem_image_of_mem _ hs))
  · have h1 := (tendsto_cone t).mul_const (Φ (z - ε * t))
    by_cases ht : t ∈ ball (0 : ℂ) 1
    · simpa [indicator_of_mem ht] using h1
    · simpa [indicator_of_notMem ht] using h1

/-- The averages over discs, in the coordinate of the unit disc. -/
theorem setAverage_area_ball (Φ : ℂ → ℝ) (z : ℂ) (hr : 0 < r) :
    ⨍ w in ball z r, Φ w ∂area = (volume.real (ball z r))⁻¹ * ∫ w in ball z r, Φ w ∧
      ⨍ w in ball z r, Φ w ∂area = Real.pi⁻¹ * ∫ t in ball (0 : ℂ) 1, Φ (z - r * t) := by
  have hp : (0 : ℝ) < Real.pi⁻¹ := by positivity
  have h1 : ⨍ w in ball z r, Φ w ∂area = (volume.real (ball z r))⁻¹ * ∫ w in ball z r, Φ w := by
    rw [setAverage_eq, measureReal_def, area, Measure.restrict_smul, integral_smul_measure,
      Measure.smul_apply]
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, mul_inv,
      measureReal_def]
    field_simp
  refine ⟨h1, ?_⟩
  have h2 := integral_chart (a := z) (s := -r) (θ := 0) (neg_ne_zero.2 hr.ne')
    ((ball z r).indicator Φ)
  have h3 : ∀ t, (ball z r).indicator Φ (chart z (-r) 0 t) =
      (ball (0 : ℂ) 1).indicator (fun t ↦ Φ (z - r * t)) t := fun t ↦ by
    have h4 : chart z (-r) 0 t = z - r * t := by
      simp only [chart, ofReal_neg, ofReal_zero, zero_mul, exp_zero, mul_one]; ring
    have h5 : z - r * t ∈ ball z r ↔ t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_real,
        Real.norm_of_nonneg hr.le, mem_ball_zero_iff]
      constructor
      · intro h; by_contra hcon; nlinarith [not_lt.1 hcon]
      · intro h; nlinarith
    rw [h4]
    by_cases ht : t ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem ht, indicator_of_mem (h5.2 ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem fun h ↦ ht (h5.1 h)]
  simp only [h3] at h2
  rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_ball, neg_sq] at h2
  rw [h1, volume_real_ball z hr.le, ← h2]
  field_simp

/-- The averages over discs are nondecreasing in the radius if `Δ₀Φ ≥ 0`. -/
theorem LocBdd.setAverage_mono (h : LocBdd Φ) (h0 : LaplacianGE Φ (fun _ ↦ 0) univ) (z : ℂ)
    (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) :
    ⨍ w in ball z r₁, Φ w ∂area ≤ ⨍ w in ball z r₂, Φ w ∂area := by
  rw [(setAverage_area_ball Φ z h1).2, (setAverage_area_ball Φ z (h1.trans_le h12)).2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_of_tendsto_of_tendsto' (h.tendsto_radMean_cone z r₁) (h.tendsto_radMean_cone z r₂)
    fun n ↦ h.radMean_mono (isRadial_cone n) (laplacian_moll_nonneg h h0) z h1 h12

theorem LocBdd.integrableOn_ball (h : LocBdd Φ) (z : ℂ) (r : ℝ) : IntegrableOn Φ (ball z r) :=
  (locallyIntegrable_iff.1 h.locallyIntegrable _ (isCompact_closedBall z r)).mono_set
    ball_subset_closedBall

/-- Upper semicontinuity bounds the averages over small discs. -/
theorem LocBdd.eventually_average_lt (h : LocBdd Φ) (hu : UpperSemicontinuousAt Φ z)
    (hy : Φ z < y) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ w in ball z r, Φ w ∂area < y := by
  obtain ⟨y', h1, h2⟩ := exists_between hy
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hu y' h1)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  refine lt_of_le_of_lt ?_ h2
  have hv : 0 < volume.real (ball z r) := by
    have := hr.1
    rw [volume_real_ball z hr.1.le]; positivity
  rw [(setAverage_area_ball Φ z hr.1).1, inv_mul_le_iff₀ hv]
  have h3 := setIntegral_mono_on (h.integrableOn_ball z r)
    (integrableOn_const (C := y') measure_ball_lt_top.ne) measurableSet_ball
    fun w hw ↦ (hball w (ball_subset_ball hr.2.le hw)).le
  rwa [setIntegral_const, smul_eq_mul] at h3

/-- The averages of a subharmonic function tend to its value. -/
theorem tendsto_average_of_isSubharmonic (hs : IsSubharmonic Φ) (z : ℂ) :
    Tendsto (fun r ↦ ⨍ w in ball z r, Φ w ∂area) (𝓝[>] 0) (𝓝 (Φ z)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ hs.locBdd.eventually_average_lt (hs.usc z) hy⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using hy.trans_le (hs.submean z r hr)

/-- The averages of a continuous function tend to its value. -/
theorem tendsto_average_of_continuous (hc : Continuous Φ) (z : ℂ) :
    Tendsto (fun r ↦ ⨍ w in ball z r, Φ w ∂area) (𝓝[>] 0) (𝓝 (Φ z)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦
    (LocBdd.of_continuous hc).eventually_average_lt (hc.upperSemicontinuous z) hy⟩
  have h := (LocBdd.of_continuous hc.neg).eventually_average_lt (z := z) (y := -y)
    (hc.neg.upperSemicontinuous z) (neg_lt_neg hy)
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  rw [(setAverage_area_ball _ z hr0).1] at hr ⊢
  simp only [Pi.neg_apply] at hr
  rw [integral_neg, mul_neg] at hr
  linarith

/-- (1514-1516): a locally bounded, upper semicontinuous function with `Δ₀Φ ≥ 0` whose averages over
small discs tend to its value at every point is subharmonic. -/
theorem isSubharmonic_of_tendsto_average (h : LocBdd Φ) (hu : UpperSemicontinuous Φ)
    (h0 : LaplacianGE Φ (fun _ ↦ 0) univ)
    (hlim : ∀ z, Tendsto (fun r ↦ ⨍ w in ball z r, Φ w ∂area) (𝓝[>] 0) (𝓝 (Φ z))) :
    IsSubharmonic Φ where
  usc := hu
  bdd := h.bdd
  submean z r hr := by
    refine le_of_tendsto (hlim z) ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with r₁ h1 using h.setAverage_mono h0 z h1.1 h1.2

theorem isSubharmonic_of_mul_le (h : LocBdd Φ) (hu : UpperSemicontinuous Φ)
    (hm : ∀ z, ∀ r > 0, volume.real (ball z r) * Φ z ≤ ∫ w in ball z r, Φ w) :
    IsSubharmonic Φ where
  usc := hu
  bdd := h.bdd
  submean z r hr := by
    have hv : 0 < volume.real (ball z r) := by rw [volume_real_ball z hr.le]; positivity
    rw [(setAverage_area_ball Φ z hr).1, le_inv_mul_iff₀ hv]
    exact hm z r hr

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E : Set ℂ} {s θ R α β : ℝ} {N : ℕ} {a : ℂ}

/-- `Ψ_N` is subharmonic on `ℂ` (1481). -/
theorem isSubharmonic_PsiN (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) (a : ℂ)
    (hs : 0 < s) (θ : ℝ) : IsSubharmonic (PsiN Q σ N a s θ) := by
  have hb := locBdd_PsiN hset N a s θ
  have hq := locBdd_hatQ hset
  obtain ⟨P, hP, hPQ, -⟩ := Potential.exists_isMinimizer hset
  have he : ∀ Z, (hatQ Q σ Z).toReal = Potential.realHat P σ Z := fun Z ↦ by
    rw [← hPQ, hP.toReal_hatQ]
  have hH : Continuous fun z ↦ 2 * (HN Q N a s θ z).re :=
    continuous_const.mul (continuous_re.comp differentiable_HN.continuous)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine isSubharmonic_of_mul_le hb (fun z y hy ↦ ?_) fun z r hr ↦ ?_
  · -- upper semicontinuity
    have h1 : UpperSemicontinuous fun z ↦ Potential.realHat P σ (chart a s θ z) :=
      hP.upperSemicontinuous_realHat.comp (continuous_chart a s θ)
    set δ := (y - PsiN Q σ N a s θ z) / (2 * (N + 1)) with hδ
    have hδ0 : 0 < δ := div_pos (sub_pos.2 hy) (by positivity)
    have hδ1 : (N + 1) * δ = (y - PsiN Q σ N a s θ z) / 2 := by rw [hδ]; field_simp
    filter_upwards [h1 z _ (lt_add_of_pos_right _ hδ0),
      hH.continuousAt.eventually_const_lt (sub_lt_self _ hδ0)] with w hw1 hw2
    simp only [PsiN, he] at hδ1 hy ⊢
    have h2 := mul_le_mul_of_nonneg_left hw1.le hN0
    nlinarith
  · -- the submean inequality: `Q̂` in the chart, and the mean value property of `Re H_N`
    have h1 := hP.submean (chart a s θ z) (mul_pos hs hr)
    have h2 := integral_chart (a := a) (s := s) (θ := θ) hs.ne'
      ((ball (chart a s θ z) (s * r)).indicator (Potential.realHat P σ))
    have h3 : ∀ w, (ball (chart a s θ z) (s * r)).indicator (Potential.realHat P σ)
        (chart a s θ w) = (ball z r).indicator
          (fun w ↦ Potential.realHat P σ (chart a s θ w)) w := fun w ↦ by
      have h5 : chart a s θ w ∈ ball (chart a s θ z) (s * r) ↔ w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, chart_sub, norm_mul, norm_mul, norm_real,
          Real.norm_of_nonneg hs.le, Limit.norm_exp_mul_I, mul_one, mem_ball, dist_eq_norm,
          mul_lt_mul_iff_right₀ hs]
      by_cases hw : w ∈ ball z r
      · rw [indicator_of_mem hw, indicator_of_mem (h5.2 hw)]
      · rw [indicator_of_notMem hw, indicator_of_notMem fun h ↦ hw (h5.1 h)]
    simp only [h3] at h2
    rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at h2
    rw [← h2, volume_real_ball _ (by positivity)] at h1
    have h4 : volume.real (ball z r) * Potential.realHat P σ (chart a s θ z) ≤
        ∫ w in ball z r, Potential.realHat P σ (chart a s θ w) := by
      rw [volume_real_ball z hr.le]
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s ^ 2)
      calc _ = Real.pi * (s * r) ^ 2 * Potential.realHat P σ (chart a s θ z) := by ring
        _ ≤ _ := h1
    have hharm := harmonicOnNhd_two_re_HN (Q := Q) (N := N) (a := a) (s := s) (θ := θ)
    have h6 : ContDiff ℝ 2 fun z ↦ -(2 * (HN Q N a s θ z).re) :=
      contDiff_iff_contDiffAt.2 fun z ↦ (hharm z (mem_univ z)).1.neg
    have h7 := TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume) (x₀ := z) (R := r)
      (f := fun z ↦ -(2 * (HN Q N a s θ z).re)) h6.contDiffOn h6.continuous.continuousOn
      fun w _ ↦ by
        have h8 := (hharm.neg w (mem_univ w)).2.self_of_nhds
        exact h8.ge
    have i1 : IntegrableOn (fun w ↦ Potential.realHat P σ (chart a s θ w)) (ball z r) := by
      have hq' : LocBdd fun w ↦ Potential.realHat P σ (chart a s θ w) := by
        have : LocBdd (Potential.realHat P σ) :=
          (funext he : (fun Z ↦ (hatQ Q σ Z).toReal) = Potential.realHat P σ) ▸ hq
        exact ⟨this.meas.comp (continuous_chart a s θ).measurable, fun K hK ↦ by
          obtain ⟨C, hC⟩ := this.bdd _ (hK.image (continuous_chart a s θ))
          exact ⟨C, fun w hw ↦ hC _ (mem_image_of_mem _ hw)⟩⟩
      exact hq'.integrableOn_ball z r
    have i2 : IntegrableOn (fun w ↦ -(2 * (HN Q N a s θ w).re)) (ball z r) :=
      (LocBdd.of_continuous hH.neg).integrableOn_ball z r
    simp only [PsiN, he, sub_eq_add_neg]
    rw [integral_add (i1.const_mul _) i2, integral_const_mul, mul_add]
    have h9 := mul_le_mul_of_nonneg_left h4 hN0
    linarith

/-- The averages of `Φ = Ψ + b_{N,R}` tend to `Φ(z)` (1513-1515). -/
theorem IsPlate.tendsto_average (H : IsPlate R α β E) (hΨ : IsSubharmonic Ψ) (z : ℂ) :
    Tendsto (fun r ↦ ⨍ w in ball z r, (Ψ w + transfer R (unif E) w) ∂area) (𝓝[>] 0)
      (𝓝 (Ψ z + transfer R (unif E) z)) := by
  refine ((tendsto_average_of_isSubharmonic hΨ z).add
    (tendsto_average_of_continuous H.continuous_transfer z)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(setAverage_area_ball _ z hr).1, (setAverage_area_ball _ z hr).1,
    (setAverage_area_ball _ z hr).1, integral_add (hΨ.locBdd.integrableOn_ball z r)
      (H.locBdd.integrableOn_ball z r), mul_add]

/-- (1513-1516): `Φ = Ψ + b_{N,R}` is subharmonic, not only equal almost everywhere to a subharmonic
function. -/
theorem IsPlate.isSubharmonic (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R)
    (hΨ : IsSubharmonic Ψ) (hE : LaplacianGE Ψ (E.indicator fun _ ↦ 2) univ) :
    IsSubharmonic fun z ↦ Ψ z + transfer R (unif E) z :=
  isSubharmonic_of_tendsto_average (hΨ.locBdd.add H.locBdd)
    (hΨ.usc.add H.continuous_transfer.upperSemicontinuous)
    (H.laplacianGE_zero hR hΨ.locBdd hE) (H.tendsto_average hΨ)

/-- The hypotheses of `lem:horm` hold for `Φ = Ψ_N + b_{N,R}` (1513-1519): along `n j → ∞`, for fixed
large `R` and all large `j`, `Φ` is subharmonic and `Δ₀Φ ≥ 4 / (17² R²)` on `B_{3R}`. -/
theorem eventually_isSubharmonic {U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ} {θ : ℕ → ℝ}
    {S : Set ℝ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (H : SeqData Q σ D p c U n a θ S) (hαβ : α < β) (hJ : Icc α β ⊆ S)
    (hR : 2 * (|α| + |β|) < R) (hR2 : 4 * Real.pi ≤ (β - α) * R) :
    ∀ᶠ j in atTop,
      IsSubharmonic (fun z ↦ PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z + transfer R
        (unif (plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R)) z) ∧
      LaplacianGE (fun z ↦ PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z + transfer R
        (unif (plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R)) z)
        (fun _ ↦ 4 / (17 ^ 2 * R ^ 2)) (ball 0 (3 * R)) := by
  filter_upwards [eventually_plate hset H hαβ hJ hR,
    H.n_tendsto.eventually (eventually_gt_atTop 0)] with j hj hN
  have hΨ := isSubharmonic_PsiN hset (n j) (a j) (scale_pos H.near.c_pos hN) (θ j)
  exact ⟨hj.1.isSubharmonic hR2 hΨ hj.2, hj.1.laplacianGE_ball hR2 hΨ.locBdd hj.2
    (inter_subset_right.trans (rect_subset_ball hR))⟩

end AKMW.Dbar

end
