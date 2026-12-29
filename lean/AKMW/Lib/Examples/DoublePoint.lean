module

public import AKMW.Lib.Examples.Sufficiency
public import AKMW.Lib.Examples.Disc
public import AKMW.Lib.Examples.Domains
public import AKMW.Lib.Examples.Fields
public import AKMW.Defs.DpField
public import AKMW.Defs.DpSet
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsDoublePoint
public import AKMW.Defs.HasTwoBranches
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The free double point (O7)

For `Q(Z) = |Z|²/7 - (2/7) log |Z - 1| - (2/7) log |Z + 1|` the equilibrium measure is one seventh
of the area of the disc `B̄_3(0)` with the discs `B_1(±1)` removed.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

open AKMW.Potential

/-- The real field of the double point witness. -/
@[expose] noncomputable def dpReal (z : ℂ) : ℝ :=
  ‖z‖ ^ 2 / 7 - 2 / 7 * Real.log ‖z - 1‖ - 2 / 7 * Real.log ‖z + 1‖

theorem dpField_of_ne {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) : dpField z = (dpReal z : EReal) := by
  rw [dpField, elog_coe h1, elog_coe h2, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub,
    ← EReal.coe_sub, dpReal, sub_neg_eq_add]

theorem dpField_eq_top {z : ℂ} (h : z = 1 ∨ z = -1) : dpField z = ⊤ := by
  have h27 : (0 : ℝ) < 2 / 7 := by norm_num
  rcases h with rfl | rfl
  · have h2 : (1 : ℂ) ≠ -1 := by norm_num
    rw [dpField, elog_self, elog_coe h2, EReal.coe_mul_bot_of_pos h27, EReal.coe_sub_bot,
      ← EReal.coe_mul, EReal.top_sub_coe]
  · have h2 : (-1 : ℂ) ≠ 1 := by norm_num
    rw [dpField, elog_self, elog_coe h2, EReal.coe_mul_bot_of_pos h27, ← EReal.coe_mul,
      ← EReal.coe_sub, EReal.coe_sub_bot]

theorem dpField_ne_bot (z : ℂ) : dpField z ≠ ⊥ := by
  by_cases h : z = 1 ∨ z = -1
  · rw [dpField_eq_top h]; exact top_ne_bot
  · rw [not_or] at h
    rw [dpField_of_ne h.1 h.2]; exact EReal.coe_ne_bot _

theorem contDiffOn_dpReal : ContDiffOn ℝ 2 dpReal {z | z ≠ 1 ∧ z ≠ -1} := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : z - 1 ≠ 0 := sub_ne_zero.2 hz.1
  have h2 : z + 1 ≠ 0 := fun h ↦ hz.2 (eq_neg_of_add_eq_zero_left h)
  have h3 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w - 1‖) z :=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ h1).log (norm_ne_zero_iff.2 h1)
  have h4 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w + 1‖) z :=
    ((contDiffAt_id.add contDiffAt_const).norm ℝ h2).log (norm_ne_zero_iff.2 h2)
  exact (((contDiff_norm_sq ℝ).contDiffAt.div_const 7).sub (h3.const_smul (2 / 7 : ℝ))).sub
    (h4.const_smul (2 / 7 : ℝ))

theorem isOpen_ne_pm_one : IsOpen {z : ℂ | z ≠ 1 ∧ z ≠ -1} :=
  isOpen_ne.inter isOpen_ne

theorem isC2On_dpField : IsC2On dpField {z | z ≠ 1 ∧ z ≠ -1} := by
  refine ⟨isOpen_ne_pm_one, fun z hz ↦ ?_, contDiffOn_dpReal.congr fun z hz ↦ ?_⟩
  · rw [dpField_of_ne hz.1 hz.2]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · rw [dpField_of_ne hz.1 hz.2, EReal.toReal_coe]

theorem dpField_neg (z : ℂ) : dpField (-z) = dpField z := by
  by_cases h : z = 1 ∨ z = -1
  · rw [dpField_eq_top h, dpField_eq_top]
    rcases h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  · rw [not_or] at h
    have h1 : -z ≠ 1 := fun h0 ↦ h.2 (by rw [← h0, neg_neg])
    have h2 : -z ≠ -1 := fun h0 ↦ h.1 (neg_injective h0)
    rw [dpField_of_ne h.1 h.2, dpField_of_ne h1 h2]
    refine congrArg Real.toEReal ?_
    rw [dpReal, dpReal, norm_neg, show -z - 1 = -(z + 1) by ring,
      show -z + 1 = -(z - 1) by ring, norm_neg, norm_neg]
    ring

theorem continuousAt_dpField_one : ContinuousAt dpField 1 := by
  have h2 : (1 : ℂ) ≠ -1 := by norm_num
  have hl : Tendsto (fun z : ℂ ↦ Real.log ‖z - 1‖) (𝓝[≠] 1) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Tendsto (fun z : ℂ ↦ ‖z - 1‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
        ((continuous_id.sub continuous_const).norm).tendsto 1
      rw [sub_self, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun z hz ↦ norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hr : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2 / 7 - 2 / 7 * Real.log ‖z + 1‖) (𝓝[≠] 1)
      (𝓝 (‖(1 : ℂ)‖ ^ 2 / 7 - 2 / 7 * Real.log ‖(1 : ℂ) + 1‖)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    have h3 : ‖(1 : ℂ) + 1‖ ≠ 0 := by
      rw [one_add_one_eq_two, Complex.norm_two]; norm_num
    exact (by fun_prop : ContinuousAt (fun z : ℂ ↦ ‖z‖ ^ 2 / 7) 1).sub
      (continuousAt_const.mul
        ((continuous_id.add continuous_const).norm.continuousAt.log h3))
  have ht : Tendsto dpReal (𝓝[≠] 1) atTop := by
    have h4 : Tendsto (fun z : ℂ ↦ -(2 / 7) * Real.log ‖z - 1‖) (𝓝[≠] 1) atTop :=
      hl.const_mul_atBot_of_neg (by norm_num)
    refine (h4.atTop_add hr).congr fun z ↦ ?_
    rw [dpReal]; ring
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] 1, z ≠ -1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds h2)
  rw [ContinuousAt, dpField_eq_top (Or.inl rfl), EReal.tendsto_nhds_top_iff_real]
  intro M
  have h5 : ∀ᶠ z : ℂ in 𝓝[≠] 1, (M : EReal) < dpField z := by
    filter_upwards [ht.eventually_gt_atTop M, hne, eventually_mem_nhdsWithin] with z h6 h7 h8
    rw [dpField_of_ne h8 h7]
    exact EReal.coe_lt_coe_iff.2 h6
  rw [eventually_nhdsWithin_iff] at h5
  refine h5.mono fun z hz ↦ ?_
  by_cases hz1 : z = 1
  · rw [hz1, dpField_eq_top (Or.inl rfl)]; exact EReal.coe_lt_top _
  · exact hz hz1

theorem continuous_dpField : Continuous dpField := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases h1 : z = 1
  · rw [h1]; exact continuousAt_dpField_one
  by_cases h2 : z = -1
  · have h3 : ContinuousAt (dpField ∘ Neg.neg) (-1 : ℂ) := by
      refine ContinuousAt.comp ?_ continuous_neg.continuousAt
      rw [neg_neg]; exact continuousAt_dpField_one
    have h4 : dpField ∘ Neg.neg = dpField := funext dpField_neg
    rwa [h4, ← h2] at h3
  · have hz : {w : ℂ | w ≠ 1 ∧ w ≠ -1} ∈ 𝓝 z := isOpen_ne_pm_one.mem_nhds ⟨h1, h2⟩
    have h3 : ∀ᶠ w in 𝓝 z, (dpReal w : EReal) = dpField w := by
      filter_upwards [hz] with w hw
      exact (dpField_of_ne hw.1 hw.2).symm
    exact (continuous_coe_real_ereal.continuousAt.comp
      (contDiffOn_dpReal.continuousOn.continuousAt hz)).congr h3

theorem isFreePotential_dpField : IsFreePotential dpField where
  ne_bot := dpField_ne_bot
  lsc := continuous_dpField.lowerSemicontinuous
  finite_open := ⟨_, isOpen_ne_pm_one, ⟨0, zero_ne_one, fun h ↦ by
      have := congrArg Complex.re h
      norm_num at this⟩, fun z hz ↦ by
    rw [dpField_of_ne hz.1 hz.2]; exact EReal.coe_ne_top _⟩
  growth := by
    refine one_lt_liminf_div_log _ ?_
    have h1 : ∀ᶠ z : ℂ in cocompact ℂ, 11 ≤ ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 11
    filter_upwards [eventually_two_log_sq_le, h1] with z hz h11
    refine ⟨hz, ?_⟩
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at h11; norm_num at h11
    have hz2 : z ≠ -1 := fun h ↦ by rw [h, norm_neg, norm_one] at h11; norm_num at h11
    rw [dpField_of_ne hz1 hz2]
    refine EReal.coe_le_coe_iff.2 ?_
    have h2 := Real.log_le_sub_one_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hz1))
    have h3 := Real.log_le_sub_one_of_pos
      (norm_pos_iff.2 (show z + 1 ≠ 0 from fun h ↦ hz2 (eq_neg_of_add_eq_zero_left h)))
    have h4 := norm_sub_le z 1
    have h5 := norm_add_le z 1
    rw [norm_one] at h4 h5
    rw [dpReal]
    nlinarith

/-! ### The measure -/

theorem measurableSet_dpSet : MeasurableSet dpSet :=
  measurableSet_closedBall.diff (measurableSet_ball.union measurableSet_ball)

theorem isClosed_dpSet : IsClosed dpSet :=
  isClosed_closedBall.sdiff (isOpen_ball.union isOpen_ball)

theorem mem_dpSet {z : ℂ} : z ∈ dpSet ↔ ‖z‖ ≤ 3 ∧ 1 ≤ ‖z - 1‖ ∧ 1 ≤ ‖z + 1‖ := by
  rw [dpSet, Set.mem_sdiff, mem_union, mem_closedBall_zero_iff, mem_ball, mem_ball, dist_eq_norm,
    dist_eq_norm, sub_neg_eq_add, not_or, not_lt, not_lt]

theorem disjoint_balls : Disjoint (ball (1 : ℂ) 1) (ball (-1) 1) := by
  refine ball_disjoint_ball ?_
  rw [dist_eq_norm, show (1 : ℂ) - -1 = 2 by norm_num, Complex.norm_two]
  norm_num

theorem balls_subset : ball (1 : ℂ) 1 ∪ ball (-1) 1 ⊆ closedBall (0 : ℂ) 3 := by
  refine union_subset ?_ ?_ <;>
  · refine ball_subset_closedBall.trans (closedBall_subset_closedBall' ?_)
    simp only [dist_zero_right, norm_neg, norm_one]
    norm_num

/-- Integration over `dpSet` is integration over the big disc minus the two small ones. -/
theorem setIntegral_dpSet {f : ℂ → ℝ} (hf : IntegrableOn f (closedBall 0 3) area) :
    ∫ w, f w ∂area.restrict dpSet = (∫ w, f w ∂area.restrict (closedBall 0 3)) -
      (∫ w, f w ∂area.restrict (closedBall 1 1)) -
      ∫ w, f w ∂area.restrict (closedBall (-1) 1) := by
  have hb : ∀ c : ℂ, ∫ w, f w ∂area.restrict (closedBall c 1) =
      ∫ w, f w ∂area.restrict (ball c 1) := by
    intro c
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · rw [closedBall_sdiff_ball, area, smul_apply, Measure.addHaar_sphere volume c, smul_zero]
    · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
  have h1 : IntegrableOn f (ball 1 1) area :=
    hf.mono_set (subset_union_left.trans balls_subset)
  have h2 : IntegrableOn f (ball (-1) 1) area :=
    hf.mono_set (subset_union_right.trans balls_subset)
  rw [dpSet, setIntegral_sdiff (measurableSet_ball.union measurableSet_ball) hf balls_subset,
    setIntegral_union disjoint_balls measurableSet_ball h1 h2, hb, hb, sub_add_eq_sub_sub]

theorem area_dpSet : area dpSet = 7 := by
  have hfin : area (closedBall (0 : ℂ) 3) ≠ ⊤ := by
    rw [area_closedBall _ (by norm_num)]; exact ENNReal.ofReal_ne_top
  have hsub : dpSet ⊆ closedBall 0 3 := sdiff_subset
  have h := setIntegral_dpSet (f := fun _ ↦ (1 : ℝ)) (integrableOn_const hfin)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h
  rw [area_closedBall _ (by norm_num), area_closedBall _ zero_le_one,
    area_closedBall _ zero_le_one, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)] at h
  have h7 : (area dpSet).toReal = 7 := by rw [h]; norm_num
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin (measure_mono hsub)), h7]
  norm_num

/-- The logarithmic potential of the area of a disc. -/
@[expose] noncomputable def discPot (z c : ℂ) (r : ℝ) : ℝ :=
  if r ≤ ‖z - c‖ then r ^ 2 * Real.log ‖z - c‖
  else r ^ 2 * Real.log r + (‖z - c‖ ^ 2 - r ^ 2) / 2

theorem integral_log_dp (z : ℂ) :
    ∫ w, Real.log ‖z - w‖ ∂(ENNReal.ofReal (1 / 7) • area.restrict dpSet) =
      (discPot z 0 3 - discPot z 1 1 - discPot z (-1) 1) / 7 := by
  have hint : IntegrableOn (fun w ↦ Real.log ‖z - w‖) (closedBall 0 3) area := by
    have h := smul_area_restrict_le (S := closedBall (0 : ℂ) 3) subset_rfl 1
    rw [one_smul, one_mul] at h
    exact integrable_log_of_le ENNReal.ofReal_ne_top h z
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), setIntegral_dpSet hint,
    integral_log_norm_sub_closedBall z 0 (by norm_num),
    integral_log_norm_sub_closedBall z 1 one_pos,
    integral_log_norm_sub_closedBall z (-1) one_pos, discPot, discPot, discPot, smul_eq_mul]
  ring

/-- The constant of the variational conditions. -/
@[expose] noncomputable def dpConst : ℝ := (9 - 18 * Real.log 3) / 7

theorem discPot_big {z : ℂ} (h : ‖z‖ ≤ 3) :
    discPot z 0 3 = 9 * Real.log 3 + (‖z‖ ^ 2 - 9) / 2 := by
  rw [discPot, sub_zero]
  split_ifs with h'
  · rw [le_antisymm h h']; norm_num
  · norm_num

theorem discPot_out {z c : ℂ} (h : 1 ≤ ‖z - c‖) : discPot z c 1 = Real.log ‖z - c‖ := by
  rw [discPot, ite_eq_left h, one_pow, one_mul]

theorem discPot_in {z c : ℂ} (h : ‖z - c‖ < 1) : discPot z c 1 = (‖z - c‖ ^ 2 - 1) / 2 := by
  rw [discPot, ite_eq_right (not_le.2 h), Real.log_one]; ring

theorem dp_eq {z : ℂ} (hz : z ∈ dpSet) :
    dpConst + 2 * ((discPot z 0 3 - discPot z 1 1 - discPot z (-1) 1) / 7) = dpReal z := by
  rw [mem_dpSet] at hz
  have h2 : 1 ≤ ‖z - -1‖ := by rw [sub_neg_eq_add]; exact hz.2.2
  rw [discPot_big hz.1, discPot_out hz.2.1, discPot_out h2, sub_neg_eq_add, dpConst, dpReal]
  ring

/-- Inside one of the small discs the field dominates the potential. -/
theorem dp_le_in {z c d : ℂ} (hz : ‖z‖ ≤ 3) (hc : ‖z - c‖ < 1) (hc0 : z ≠ c)
    (hd : 1 ≤ ‖z - d‖) :
    dpConst + 2 * ((discPot z 0 3 - discPot z c 1 - discPot z d 1) / 7) ≤
      ‖z‖ ^ 2 / 7 - 2 / 7 * Real.log ‖z - c‖ - 2 / 7 * Real.log ‖z - d‖ := by
  rw [discPot_big hz, discPot_in hc, discPot_out hd, dpConst]
  have h0 : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc0)
  have h1 := Real.log_le_sub_one_of_pos (pow_pos h0 2)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

theorem dp_le {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    dpConst + 2 * ((discPot z 0 3 - discPot z 1 1 - discPot z (-1) 1) / 7) ≤ dpReal z := by
  have hadd : z - -1 = z + 1 := sub_neg_eq_add z 1
  rcases le_or_gt ‖z‖ 3 with h3 | h3
  · rcases lt_or_ge ‖z - 1‖ 1 with ha | ha
    · have hb : 1 ≤ ‖z - -1‖ := by
        have := norm_sub_le (z - -1) (z - 1)
        rw [show z - -1 - (z - 1) = 2 by ring, Complex.norm_two] at this
        linarith
      have := dp_le_in h3 ha hz1 hb
      rwa [dpReal, ← hadd]
    rcases lt_or_ge ‖z + 1‖ 1 with hb | hb
    · have := dp_le_in (c := -1) (d := 1) h3 (by rwa [hadd]) hz2 ha
      rw [hadd] at this
      rw [dpReal, show discPot z 0 3 - discPot z 1 1 - discPot z (-1) 1 =
        discPot z 0 3 - discPot z (-1) 1 - discPot z 1 1 by ring]
      linarith
    exact (dp_eq (mem_dpSet.2 ⟨h3, ha, hb⟩)).le
  · have ha : 1 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    have hb : 1 ≤ ‖z - -1‖ := by
      have := norm_sub_norm_le z (-1)
      rw [norm_neg, norm_one] at this
      linarith
    have h0 : 0 < ‖z‖ := by linarith
    have hbig : discPot z 0 3 = 9 * Real.log ‖z‖ := by
      rw [discPot, sub_zero, ite_eq_left h3.le]; norm_num
    rw [hbig, discPot_out ha, discPot_out hb, hadd, dpConst, dpReal]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (‖z‖ / 3) ^ 2 by positivity)
    rw [Real.log_pow, Real.log_div h0.ne' three_ne_zero] at h1
    push_cast at h1
    nlinarith

theorem isProbabilityMeasure_dp :
    IsProbabilityMeasure (ENNReal.ofReal (1 / 7) • area.restrict dpSet) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, area_dpSet, smul_eq_mul,
    show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem isEquilibrium_dp :
    IsEquilibrium univ dpField (ENNReal.ofReal (1 / 7) • area.restrict dpSet) := by
  have := isProbabilityMeasure_dp
  have hle := smul_area_restrict_le (S := dpSet) (R := 3) sdiff_subset (ENNReal.ofReal (1 / 7))
  refine isEquilibrium_of_variational (R := 3) dpField_ne_bot
    continuous_dpField.lowerSemicontinuous
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle (by simp) dpConst
    (fun z _ ↦ ?_) ?_
  · by_cases h : z = 1 ∨ z = -1
    · rw [dpField_eq_top h]; exact le_top
    · rw [not_or] at h
      rw [dpField_of_ne h.1 h.2, integral_log_dp]
      exact EReal.coe_le_coe_iff.2 (dp_le h.1 h.2)
  · refine Measure.ae_smul_measure ((ae_restrict_mem measurableSet_dpSet).mono fun z hz ↦ ?_) _
    have h := mem_dpSet.1 hz
    have h1 : z ≠ 1 := fun h0 ↦ by
      rw [h0, sub_self, norm_zero] at h; linarith [h.2.1]
    have h2 : z ≠ -1 := fun h0 ↦ by
      rw [h0, neg_add_cancel, norm_zero] at h; linarith [h.2.2]
    rw [dpField_of_ne h1 h2, integral_log_dp, dp_eq hz]

/-! ### The support -/

/-- The interior points used to approximate `dpSet`. -/
theorem mem_interior_dpSet {z : ℂ} (h3 : ‖z‖ < 3) (h1 : 1 < ‖z - 1‖) (h2 : 1 < ‖z + 1‖) :
    z ∈ interior dpSet := by
  have ho : IsOpen {w : ℂ | ‖w‖ < 3 ∧ 1 < ‖w - 1‖ ∧ 1 < ‖w + 1‖} :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt continuous_const (continuous_id.add continuous_const).norm))
  refine interior_maximal (fun w hw ↦ ?_) ho ⟨h3, h1, h2⟩
  exact mem_dpSet.2 ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩

/-- A point is in the closure of a set which contains a curve ending at it. -/
theorem mem_closure_of_curve {S : Set ℂ} {x : ℂ} (γ : ℝ → ℂ) (t₀ : ℝ) (l : Filter ℝ) [l.NeBot]
    (hl : l ≤ 𝓝 t₀) (hγ : Continuous γ) (h0 : γ t₀ = x) (h : ∀ᶠ t in l, γ t ∈ S) :
    x ∈ closure S :=
  h0 ▸ mem_closure_of_tendsto (hγ.continuousAt.tendsto.mono_left hl) h

/-- A point of a small circle through `0` is approached from outside. -/
theorem mem_closure_of_circle {x c : ℂ} (hx : ‖x - c‖ = 1) (hx' : 1 < ‖x + c‖)
    (hx3 : ‖x‖ < 3) (S : Set ℂ) (hS : ∀ w : ℂ, ‖w‖ < 3 → 1 < ‖w - c‖ → 1 < ‖w + c‖ → w ∈ S) :
    x ∈ closure S := by
  have hγ : Continuous fun t : ℝ ↦ c + (t : ℂ) * (x - c) := by fun_prop
  refine mem_closure_of_curve _ 1 (𝓝[>] 1) nhdsWithin_le_nhds hγ (by simp) ?_
  have h1 : ∀ᶠ t : ℝ in 𝓝 1, ‖c + (t : ℂ) * (x - c)‖ < 3 ∧ 1 < ‖c + (t : ℂ) * (x - c) + c‖ := by
    have hx1 : c + ((1 : ℝ) : ℂ) * (x - c) = x := by simp
    refine Filter.Eventually.and ?_ ?_
    · exact hγ.norm.continuousAt.eventually_lt_const
        (show ‖c + ((1 : ℝ) : ℂ) * (x - c)‖ < 3 by rwa [hx1])
    · exact (hγ.add continuous_const).norm.continuousAt.eventually_const_lt
        (show 1 < ‖c + ((1 : ℝ) : ℂ) * (x - c) + c‖ by rwa [hx1])
  filter_upwards [nhdsWithin_le_nhds h1, eventually_mem_nhdsWithin] with t ht ht1
  have ht1' : (1 : ℝ) < t := ht1
  refine hS _ ht.1 ?_ ht.2
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, hx, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  exact ht1'

theorem dpSet_subset_closure_interior : dpSet ⊆ closure (interior dpSet) := by
  intro x hx
  rw [mem_dpSet] at hx
  obtain ⟨h3, h1, h2⟩ := hx
  rcases eq_or_ne x 0 with rfl | hx0
  · have hγ : Continuous fun t : ℝ ↦ (t : ℂ) * I := by fun_prop
    refine mem_closure_of_curve _ 0 (𝓝[>] 0) nhdsWithin_le_nhds hγ (by simp) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hn : ∀ c : ℂ, c.re ^ 2 = 1 → c.im = 0 → 1 < ‖(t : ℂ) * I - c‖ := by
      intro c hr hi
      refine (one_lt_sq_iff₀ (norm_nonneg _)).1 ?_
      rw [Complex.sq_norm, normSq_apply]
      simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        sub_im, mul_im, add_zero, hi, sub_zero]
      nlinarith [pow_pos ht.1 2]
    refine mem_interior_dpSet ?_ (hn 1 (by simp) (by simp)) ?_
    · rw [norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      linarith [ht.2]
    · have := hn (-1) (by simp) (by simp)
      rwa [sub_neg_eq_add] at this
  rcases h3.lt_or_eq with h3 | h3
  swap
  · have hγ : Continuous fun t : ℝ ↦ (t : ℂ) * x := by fun_prop
    refine mem_closure_of_curve _ 1 (𝓝[<] 1) nhdsWithin_le_nhds hγ (by simp) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hn : ‖(t : ℂ) * x‖ = t * 3 := by
      rw [norm_mul, Complex.norm_real, h3, Real.norm_eq_abs, abs_of_pos ht0]
    refine mem_interior_dpSet (by linarith [ht.2]) ?_ ?_
    · have := norm_sub_norm_le ((t : ℂ) * x) 1
      rw [hn, norm_one] at this
      linarith [ht.1]
    · have := norm_sub_norm_le ((t : ℂ) * x) (-1)
      rw [hn, norm_neg, norm_one, sub_neg_eq_add] at this
      linarith [ht.1]
  have hnot : ¬ (‖x - 1‖ = 1 ∧ ‖x + 1‖ = 1) := by
    rintro ⟨ha, hb⟩
    have ha' := congrArg (· ^ 2) ha
    have hb' := congrArg (· ^ 2) hb
    simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero, one_pow,
      add_re, add_im, add_zero] at ha' hb'
    refine hx0 (Complex.ext ?_ ?_)
    · simp only [zero_re]; nlinarith
    · simp only [zero_im]
      have : x.re = 0 := by nlinarith
      rw [this] at ha'
      have : x.im * x.im = 0 := by nlinarith
      exact mul_self_eq_zero.1 this
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact subset_closure (mem_interior_dpSet h3 h1 h2)
    · refine mem_closure_of_circle (c := -1) (by rw [sub_neg_eq_add]; exact h2.symm)
        (by rwa [← sub_eq_add_neg]) h3 _ fun w hw ha hb ↦ ?_
      rw [sub_neg_eq_add] at ha
      rw [← sub_eq_add_neg] at hb
      exact mem_interior_dpSet hw hb ha
  · have h2' : 1 < ‖x + 1‖ := h2.lt_of_ne fun h ↦ hnot ⟨h1.symm, h.symm⟩
    exact mem_closure_of_circle (c := 1) h1.symm h2' h3 _
      fun w hw ha hb ↦ mem_interior_dpSet hw ha hb

theorem support_dp :
    (ENNReal.ofReal (1 / 7) • area.restrict dpSet).support = dpSet :=
  support_smul_area_restrict isClosed_dpSet dpSet_subset_closure_interior
    (ENNReal.ofReal_pos.2 (by norm_num)).ne'

theorem freeSetting_dp :
    FreeSetting dpField (ENNReal.ofReal (1 / 7) • area.restrict dpSet) dpSet where
  potential := isFreePotential_dpField
  equilibrium := isEquilibrium_dp
  droplet := support_dp.symm
  smooth := by
    refine ⟨_, isClosed_dpSet.frontier_subset.trans fun z hz ↦ ?_, isC2On_dpField⟩
    have h := mem_dpSet.1 hz
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [h0, sub_self, norm_zero] at h; linarith [h.2.1]
    · rw [h0, neg_add_cancel, norm_zero] at h; linarith [h.2.2]

/-! ### The geometry at `0` -/

theorem isDoublePoint_dpSet : IsDoublePoint dpSet 0 := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have h2 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have l1 := lens (a := 1) one_ne_zero one_pos h1.ge
  have l2 := lens (a := -1) (neg_ne_zero.2 one_ne_zero) one_pos h2.ge
  rw [h1] at l1
  rw [h2] at l2
  refine ⟨1, one_pos, _, _, ?_, ?_, l1.1, l2.1, l1.2, l2.2⟩
  · rw [dpSet, sdiff_sdiff_right, sdiff_eq_empty.2
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))), empty_union,
      inter_union_distrib_left]
  · exact disjoint_balls.mono inter_subset_right inter_subset_right

/-- The half width of the branches at `0`. -/
@[expose] noncomputable def dpWidth (y : ℝ) : ℝ := 1 - √(1 - y ^ 2)

theorem isArcPair_dp : IsArcPair (fun y ↦ -dpWidth y) dpWidth (1 / 2) := by
  have hpos : ∀ y ∈ Ico (0 : ℝ) (1 / 2), 1 - y ^ 2 ≠ 0 := by
    intro y hy
    have h1 := hy.1
    have h2 := hy.2
    nlinarith
  have hc : ContDiffOn ℝ 1 dpWidth (Ico 0 (1 / 2)) :=
    contDiffOn_const.sub ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt hpos)
  have h0 : dpWidth 0 = 0 := by simp [dpWidth]
  have hd : HasDerivAt dpWidth 0 0 := by
    have h := (((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).sqrt (by norm_num)).const_sub 1
    change HasDerivAt (fun y : ℝ ↦ 1 - √(1 - y ^ 2)) 0 0
    exact h.congr_deriv (by simp)
  refine ⟨by norm_num, hc.neg, hc, by rw [h0, neg_zero], h0, ?_, hd.hasDerivWithinAt, fun y hy ↦ ?_⟩
  · have := hd.neg.hasDerivWithinAt (s := Ico (0 : ℝ) (1 / 2))
    rwa [neg_zero] at this
  · have h1 := hy.1
    have h2 := hy.2
    have h3 : √(1 - y ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith
    rw [dpWidth]
    linarith

theorem mem_dpSet_near {z : ℂ} (hz : ‖z‖ < 1 / 2) : z ∈ dpSet ↔ |z.re| ≤ dpWidth |z.im| := by
  have hre := (abs_re_le_norm z).trans_lt hz
  have him := (abs_im_le_norm z).trans_lt hz
  have hsq : 0 ≤ 1 - |z.im| ^ 2 := by nlinarith [abs_nonneg z.im]
  have key : ∀ c : ℝ, c ^ 2 = 1 → (1 ≤ ‖z - c‖ ↔ 2 * c * z.re ≤ z.re ^ 2 + z.im ^ 2) := by
    intro c hc
    rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    constructor <;> intro h <;> nlinarith
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  simp only [ofReal_one, ofReal_neg, sub_neg_eq_add] at k1 k2
  rw [mem_dpSet, and_iff_right (by linarith), k1, k2, dpWidth, le_sub_comm,
    Real.sqrt_le_left (by linarith), sq_abs]
  have h1 := sq_abs z.re
  constructor
  · rintro ⟨ha, hb⟩
    have h2 : 2 * |z.re| ≤ z.re ^ 2 + z.im ^ 2 := by
      rcases abs_cases z.re with h | h <;> rw [h.1] <;> linarith
    nlinarith
  · intro h
    have h2 : 2 * |z.re| ≤ z.re ^ 2 + z.im ^ 2 := by nlinarith
    constructor <;> linarith [le_abs_self z.re, neg_abs_le z.re]

theorem mem_branch_one {z : ℂ} :
    z ∈ branch 0 1 (fun y ↦ -dpWidth y) dpWidth (1 / 2) ↔
      0 < z.im ∧ z.im < 1 / 2 ∧ |z.re| ≤ dpWidth z.im := by
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4, rfl⟩
    simp only [zero_add, one_mul, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, add_re, mul_re, sub_self]
    exact ⟨h1, h2, abs_le.2 ⟨h3, h4⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z.re, z.im, h1, h2, (abs_le.1 h3).1, (abs_le.1 h3).2,
      by rw [zero_add, one_mul, re_add_im]⟩

theorem mem_branch_neg_one {z : ℂ} :
    z ∈ branch 0 (-1) (fun y ↦ -dpWidth y) dpWidth (1 / 2) ↔
      0 < -z.im ∧ -z.im < 1 / 2 ∧ |z.re| ≤ dpWidth (-z.im) := by
  have h : z ∈ branch 0 (-1) (fun y ↦ -dpWidth y) dpWidth (1 / 2) ↔
      -z ∈ branch 0 1 (fun y ↦ -dpWidth y) dpWidth (1 / 2) := by
    constructor
    · rintro ⟨x, y, h1, h2, h3, h4, rfl⟩
      exact ⟨x, y, h1, h2, h3, h4, by ring⟩
    · rintro ⟨x, y, h1, h2, h3, h4, h5⟩
      exact ⟨x, y, h1, h2, h3, h4, by rw [← neg_neg z, h5]; ring⟩
  rw [h, mem_branch_one, neg_im, neg_re, abs_neg]

theorem hasTwoBranches_dpSet :
    HasTwoBranches dpSet 0 1 (fun y ↦ -dpWidth y) dpWidth (1 / 2) := by
  refine ⟨norm_one, isArcPair_dp, _, _, _, isArcPair_dp, 1 / 2, by norm_num, ?_⟩
  ext z
  refine and_congr_left fun hz ↦ ?_
  rw [mem_ball_zero_iff] at hz
  have him := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  rw [mem_dpSet_near hz, mem_union, mem_union, mem_singleton_iff, mem_branch_one,
    mem_branch_neg_one]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at h; exact lt_irrefl _ h
    have h1 : 0 < -z.im := neg_pos.2 h
    have h2 : -z.im < 1 / 2 := by linarith [him.1]
    simp only [h0, h.not_gt, h1, h2, false_or, false_and, true_and, abs_of_neg h]
  · rw [h, abs_zero, show dpWidth 0 = 0 by simp [dpWidth], abs_nonpos_iff, neg_zero]
    simp only [lt_irrefl, false_and, or_false]
    exact ⟨fun h0 ↦ Complex.ext h0 h, fun h0 ↦ by rw [h0, zero_re]⟩
  · have h0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at h; exact lt_irrefl _ h
    have h1 : ¬ 0 < -z.im := by linarith
    simp only [h0, h, h1, him.2, false_or, false_and, or_false, true_and, abs_of_pos h]

theorem fieldLap_dpField_zero : fieldLap dpField 0 = 1 / 7 := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | z ≠ 1 ∧ z ≠ -1} := ⟨zero_ne_one, fun h ↦ by
    have := congrArg Complex.re h
    norm_num at this⟩
  have h1 : (fun w ↦ (dpField w).toReal) =ᶠ[𝓝 0]
      (1 / 7 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) + (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w - 1‖) +
        (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w + 1‖) := by
    filter_upwards [isOpen_ne_pm_one.mem_nhds h0] with w hw
    rw [dpField_of_ne hw.1 hw.2, EReal.toReal_coe, dpReal]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hh1 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w - 1‖) 0 :=
    AnalyticAt.harmonicAt_log_norm (analyticAt_id.sub analyticAt_const) (by simp)
  have hh2 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w + 1‖) 0 :=
    AnalyticAt.harmonicAt_log_norm (analyticAt_id.add analyticAt_const) (by simp)
  have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) 0 := (contDiff_norm_sq ℝ).contDiffAt
  have hΔq : Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ 2) 0 = 4 := by
    have h := TauCeti.laplacian_norm_sub_sq (0 : ℂ) 0
    simp only [sub_zero] at h
    rw [h, Complex.finrank_real_complex]
    norm_num
  have ha : ContDiffAt ℝ 2 ((1 / 7 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) 0 := hq.const_smul (1 / 7 : ℝ)
  have hb : ContDiffAt ℝ 2 ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w - 1‖) 0 :=
    hh1.1.const_smul (-(2 / 7) : ℝ)
  have hc : ContDiffAt ℝ 2 ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w + 1‖) 0 :=
    hh2.1.const_smul (-(2 / 7) : ℝ)
  have hsum : Laplacian.laplacian ((1 / 7 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) +
      (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w - 1‖) +
      (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w + 1‖)) 0 = 4 / 7 := by
    have sa : Laplacian.laplacian ((1 / 7 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) 0 = 4 / 7 := by
      rw [InnerProductSpace.laplacian_smul _ hq, hΔq]; norm_num
    have sb : Laplacian.laplacian ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w - 1‖) 0 = 0 := by
      have h0 : Laplacian.laplacian (fun w : ℂ ↦ Real.log ‖w - 1‖) 0 = 0 := hh1.2.eq_of_nhds
      rw [InnerProductSpace.laplacian_smul _ hh1.1, h0, smul_zero]
    have sc : Laplacian.laplacian ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w + 1‖) 0 = 0 := by
      have h0 : Laplacian.laplacian (fun w : ℂ ↦ Real.log ‖w + 1‖) 0 = 0 := hh2.2.eq_of_nhds
      rw [InnerProductSpace.laplacian_smul _ hh2.1, h0, smul_zero]
    have hab : ContDiffAt ℝ 2 ((1 / 7 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) +
      (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w - 1‖)) 0 := ha.add hb
    rw [hab.laplacian_add hc, ha.laplacian_add hb, sa, sb, sc, add_zero, add_zero]
  change Laplacian.laplacian (fun w ↦ (dpField w).toReal) 0 / 4 = 1 / 7
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds, hsum]
  norm_num

end AKMW.Examples

end
