module

public import AKMW.Lib.Limit.PotentialBound
public import AKMW.Lib.Limit.MNLimit
public import AKMW.Lib.Limit.LimitPotential

/-!
# The bounds of (992-1025) for a sequence of rescaled problems

The subtracted potential is bounded on `B_R` uniformly in `N` (1002-1012); on a disc `B` with
closure in the interior of the strip, the harmonic polynomial `P_N` is bounded a.e. on
`E_N = B ∩ D_N`, `|B \ E_N| → 0`, and the coefficients of `P_N` are bounded uniformly in `N`
(1014-1025).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ}

/-- (992-1012). `μ_j` has a density `≤ 4` on `|w| < η / s_j`, with `η` independent of `R`. For
`R ≥ 1` there is `C_R` such that for large `j`: `2 R < η / s_j`; the contribution of `|w| ≤ 2 R` is
at most `C_R`; the tail integral is at most `C_R`; and the integral (997-1001) of the absolute
value is at most `C_R`, for all `|z| ≤ R`. -/
theorem SeqData.potential_bound (H : SeqData Q σ D p c U n a θ S) :
    ∃ η > 0, (∀ᶠ j in atTop, HasDensityOn (resc σ (n j) (a j) (scale c (n j)) (θ j))
        (fun z ↦ lapPsiN Q D c (n j) (a j) (θ j) z / 2) 4 (η / scale c (n j))) ∧
      ∀ R ≥ 1, ∃ C : ℝ, ∀ᶠ j in atTop,
        let μ := resc σ (n j) (a j) (scale c (n j)) (θ j)
        2 * R < η / scale c (n j) ∧
        (∀ z, ‖z‖ ≤ R → ∫⁻ w in closedBall 0 (2 * R), ‖subKer z w‖ₑ ∂μ ≤ ENNReal.ofReal C) ∧
        tail μ (2 * R) ≤ ENNReal.ofReal C ∧
        ∀ z, ‖z‖ ≤ R → ∫⁻ w, ‖subKer z w‖ₑ ∂μ ≤ ENNReal.ofReal C ∧
          Integrable (subKer z) μ ∧ |subPot μ z| ≤ C := by
  have hc := H.near.c_pos
  obtain ⟨η', hη', hηU⟩ := Metric.isOpen_iff.1 H.near.c2.1 p H.mem
  set η := η' / 2 with hη
  have hη0 : 0 < η := by positivity
  have hev : ∀ᶠ j in atTop, 0 < n j ∧ ball (a j) η ⊆ U := by
    filter_upwards [Metric.tendsto_nhds.1 H.a_tendsto η hη0,
      H.n_tendsto.eventually (eventually_gt_atTop 0)] with j e1 e2
    refine ⟨e2, fun Z hZ ↦ hηU ?_⟩
    have := dist_triangle Z (a j) p
    rw [mem_ball] at hZ ⊢; linarith
  have hdens : ∀ᶠ j in atTop, HasDensityOn (resc σ (n j) (a j) (scale c (n j)) (θ j))
      (fun z ↦ lapPsiN Q D c (n j) (a j) (θ j) z / 2) 4 (η / scale c (n j)) := by
    filter_upwards [hev] with j hj
    have hs := scale_pos hc hj.1
    refine resc_density H.near hj.1 fun z hz ↦ hj.2 ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ hs] at hz
    rw [mem_ball, dist_eq_norm, norm_chart_sub_center (a j) hs.le]; linarith
  refine ⟨η, hη0, hdens, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨C₁, h₁⟩ := exists_near_part_le 4 hR0.le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_tail_resc_le
  set T := (C₂ + 1 / (c * η ^ 2)) / R with hT
  have hT0 : 0 ≤ T := by positivity
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hsmall : ∀ᶠ j in atTop, 2 * R < η / scale c (n j) := by
    have := Metric.tendsto_nhds.1 ((tendsto_scale hc).comp H.n_tendsto) (η / (2 * R))
      (by positivity)
    filter_upwards [this, hev] with j h3 h4
    have hs := scale_pos hc h4.1
    rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_pos hs, lt_div_iff₀ (by positivity)] at h3
    rw [lt_div_iff₀ hs]; linarith
  refine ⟨|C₁| + R ^ 3 * T, ?_⟩
  filter_upwards [hev, hdens, hsmall] with j h3 h4 h5
  intro μ
  have b1 : C₁ ≤ |C₁| + R ^ 3 * T := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  have b2 : T ≤ |C₁| + R ^ 3 * T := by
    have := le_mul_of_one_le_left hT0 hR3
    linarith [abs_nonneg C₁]
  have hnear : ∀ z, ‖z‖ ≤ R →
      ∫⁻ w in closedBall 0 (2 * R), ‖subKer z w‖ₑ ∂μ ≤ ENNReal.ofReal C₁ := h₁ μ _ _ h5 h4
  have htail : tail μ (2 * R) ≤ ENNReal.ofReal T := by
    obtain ⟨g1, g2⟩ := h₂ (θ := θ j) H.near h3.1 hη0 h3.2 hR0 h5
    exact g1.trans (ENNReal.ofReal_le_ofReal g2)
  refine ⟨h5, fun z hz ↦ (hnear z hz).trans (ENNReal.ofReal_le_ofReal b1),
    htail.trans (ENNReal.ofReal_le_ofReal b2), fun z hz ↦ ?_⟩
  have hall : ∫⁻ w, ‖subKer z w‖ₑ ∂μ ≤ ENNReal.ofReal (|C₁| + R ^ 3 * T) := by
    calc ∫⁻ w, ‖subKer z w‖ₑ ∂μ ≤ ∫⁻ w in closedBall 0 (2 * R) ∪ (ball 0 (2 * R))ᶜ,
          ‖subKer z w‖ₑ ∂μ := by
          rw [show closedBall (0 : ℂ) (2 * R) ∪ (ball 0 (2 * R))ᶜ = univ from
            eq_univ_of_forall fun w ↦ (em (w ∈ ball (0 : ℂ) (2 * R))).imp
              (fun h ↦ ball_subset_closedBall h) id, Measure.restrict_univ]
      _ ≤ _ := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal |C₁| + ENNReal.ofReal (R ^ 3) * ENNReal.ofReal T := by
          refine add_le_add ((hnear z hz).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) ?_
          exact (lintegral_far_le hz (by linarith) le_rfl).trans (mul_le_mul' le_rfl htail)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  refine ⟨hall, ⟨(measurable_subKer z).aestronglyMeasurable, hall.trans_lt
    ENNReal.ofReal_lt_top⟩, ?_⟩
  have h6 := (eNorm_integral_le_lintegral_eNorm (μ := μ) (subKer z)).trans hall
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  exact h6

/-- (1016): `|B \ E_N| → 0`. -/
theorem SeqData.tendsto_area_sdiff (H : SeqData Q σ D p c U n a θ S) {z₀ : ℂ} {ρ : ℝ}
    (hB : ball z₀ ρ ⊆ AKMW.strip S) :
    Tendsto (fun j ↦ AKMW.area (ball z₀ ρ \ rescaledSet D (a j) (scale c (n j)) (θ j)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H.area (‖z₀‖ + ρ))
    (fun _ ↦ bot_le) fun j ↦ measure_mono fun z hz ↦ ⟨Or.inr ⟨hB hz.1, hz.2⟩, ?_⟩
  exact ball_subset_ball' (by simp [add_comm]) hz.1

/-- (1014-1025): any harmonic polynomial `q` with `Ψ_N = (997-1001) + q` on `B` is bounded a.e. on
`E_N = B ∩ D_N`, and its coefficients are bounded; for each `B`, one constant serves for all
large `N`. -/
theorem SeqData.harmonic_part_bound (H : SeqData Q σ D p c U n a θ S) {z₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball z₀ ρ ⊆ AKMW.strip S) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ q : ℝ × ℂ × ℂ,
      (∀ z ∈ ball z₀ ρ, PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z =
        subPot (resc σ (n j) (a j) (scale c (n j)) (θ j)) z + hq q z) →
      (∀ᵐ z ∂AKMW.area.restrict (ball z₀ ρ ∩ rescaledSet D (a j) (scale c (n j)) (θ j)),
        |hq q z| ≤ C) ∧ ‖q‖ ≤ C := by
  obtain ⟨η, -, -, hbd⟩ := H.potential_bound
  set R := ‖z₀‖ + ρ + 1 with hR
  have hBR : ∀ z ∈ ball z₀ ρ, ‖z‖ ≤ R := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub z₀ z
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨C₁, h₁⟩ := hbd R (by linarith [norm_nonneg z₀])
  obtain ⟨K, hK, δ, hδ, hcoef⟩ := exists_norm_le_of_large z₀ hρ
  set ε := R ^ 2 + 1 + |C₁| with hε
  have hε0 : 0 ≤ ε := by positivity
  refine ⟨max ε (K * ε), ?_⟩
  filter_upwards [h₁, H.eventually_mem R, uniform_of_locallyUniform H.VN_tendsto R one_pos,
    (H.tendsto_area_sdiff hB).eventually_le_const hδ] with j g1 g2 g3 g4 q hq'
  have hEm : MeasurableSet (rescaledSet D (a j) (scale c (n j)) (θ j)) :=
    (continuous_chart _ _ _).measurable H.near.measD
  have hae : ∀ᵐ z ∂AKMW.area, z ∈ ball z₀ ρ ∩ rescaledSet D (a j) (scale c (n j)) (θ j) →
      |hq q z| ≤ ε := by
    filter_upwards [H.near.PsiN_eq_VN g2.1 (a j) (θ j)] with z hz hzE
    have hzR := hBR z hzE.1
    have e1 := hz ⟨hzE.2, g2.2 z hzR⟩
    have e2 := hq' z hzE.1
    have e3 := abs_le.1 (g3 z hzR)
    have e4 := abs_le.1 ((g1.2.2.2 z hzR).2.2)
    have e5 : ‖z‖ ^ 2 ≤ R ^ 2 := by gcongr
    have e6 : 0 ≤ ‖z‖ ^ 2 := by positivity
    have e7 := le_abs_self C₁
    rw [abs_le]
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  refine ⟨((ae_restrict_iff' (measurableSet_ball.inter hEm)).2 hae).mono fun z hz ↦
    hz.trans (le_max_left _ _), (hcoef q ε ((measure_mono_ae ?_).trans g4)).trans
      (le_max_right _ _)⟩
  filter_upwards [hae] with z hz hzB
  exact ⟨hzB.1, fun hzE ↦ hzB.2 (hz ⟨hzB.1, hzE⟩)⟩

/-- (992-1025) in the setting of the lemma, along particle numbers `n j → ∞`: the decomposition
of `Ψ_N` with harmonic polynomials `P_N` of degree at most two, the uniform bound of the subtracted
potential on `B_R`, the uniform bound of the coefficients of `P_N`, and on every disc `B` with
closure in the interior of the strip `|B \ E_N| → 0` and `|P_N| ≤ C_B` a.e. on `E_N`. -/
theorem harmonic_part_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ P : ℕ → ℝ × ℂ × ℂ,
      (∀ R : ℝ, ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ R →
        PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z =
          subPot (resc σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) z + hq (P j) z) ∧
      (∀ R : ℝ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ R →
        Integrable (subKer z) (resc σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) ∧
        |subPot (resc σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) z| ≤ C) ∧
      (∃ C : ℝ, ∀ᶠ j in atTop, ‖P j‖ ≤ C) ∧
      ∀ (z₀ : ℂ) (ρ : ℝ), 0 < ρ → closedBall z₀ ρ ⊆ interior (strip S) →
        Tendsto (fun j ↦ area (ball z₀ ρ \
          rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))) atTop (𝓝 0) ∧
        ∃ C : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict (ball z₀ ρ ∩
          rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)), |hq (P j) z| ≤ C := by
  classical
  obtain ⟨U, H⟩ := exists_seqData hset (densityNear_of_setting hset hp hc) hc hn ha θ hS harea
  set c := fieldLap Q p with hcdef
  have hdec : ∀ j, ∃ q : ℝ × ℂ × ℂ, 0 < n j → ∀ z, chart (a j) (scale c (n j)) (θ j) z ∈ U →
      PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z =
        subPot (resc σ (n j) (a j) (scale c (n j)) (θ j)) z + hq q z := fun j ↦ by
    by_cases hj : 0 < n j
    · obtain ⟨q, hq⟩ := exists_PsiN_eq H.near hj (a j) (θ j)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose P hP using hdec
  have hPR : ∀ R : ℝ, ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ R →
      PsiN Q σ (n j) (a j) (scale c (n j)) (θ j) z =
        subPot (resc σ (n j) (a j) (scale c (n j)) (θ j)) z + hq (P j) z := fun R ↦ by
    filter_upwards [H.eventually_mem R] with j hj z hz using hP j hj.1 z (hj.2 z hz)
  have hbd : ∀ (z₀ : ℂ) (ρ : ℝ), 0 < ρ → ball z₀ ρ ⊆ strip S → ∃ C : ℝ, ∀ᶠ j in atTop,
      (∀ᵐ z ∂area.restrict (ball z₀ ρ ∩ rescaledSet D (a j) (scale c (n j)) (θ j)),
        |hq (P j) z| ≤ C) ∧ ‖P j‖ ≤ C := fun z₀ ρ hρ hB ↦ by
    obtain ⟨C, hC⟩ := H.harmonic_part_bound hρ hB
    refine ⟨C, ?_⟩
    filter_upwards [hC, hPR (‖z₀‖ + ρ)] with j h1 h2
    refine h1 (P j) fun z hz ↦ h2 z ?_
    have := ball_subset_ball' (ε₂ := ‖z₀‖ + ρ) (y := (0 : ℂ)) (by simp [add_comm]) hz
    exact (mem_ball_zero_iff.1 this).le
  refine ⟨P, hPR, fun R ↦ ?_, ?_, fun z₀ ρ hρ hB ↦ ?_⟩
  · obtain ⟨η, -, -, h⟩ := H.potential_bound
    obtain ⟨C, hC⟩ := h (max R 1) (le_max_right _ _)
    refine ⟨C, ?_⟩
    filter_upwards [hC] with j hj z hz
    exact (hj.2.2.2 z (hz.trans (le_max_left _ _))).2
  · obtain ⟨z₀, ρ, hρ, hB⟩ := exists_closedBall_subset_strip hS
    obtain ⟨C, hC⟩ := hbd z₀ ρ hρ (ball_subset_closedBall.trans hB)
    exact ⟨C, hC.mono fun j hj ↦ hj.2⟩
  · have hB' : ball z₀ ρ ⊆ strip S := (ball_subset_closedBall.trans hB).trans interior_subset
    obtain ⟨C, hC⟩ := hbd z₀ ρ hρ hB'
    exact ⟨H.tendsto_area_sdiff hB', C, hC.mono fun j hj ↦ hj.1⟩

end AKMW.Limit

end
