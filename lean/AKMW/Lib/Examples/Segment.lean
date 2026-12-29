module

public import AKMW.Lib.Examples.Sufficiency
public import AKMW.Lib.Examples.Disc
public import AKMW.Lib.Examples.Domains
public import AKMW.Lib.Examples.Fields
public import AKMW.Defs.SegField
public import AKMW.Defs.SegSet
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.IsDoublePoint
public import AKMW.Defs.ExpWeight
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The disc with a segment (paper 259-265)

For `Q(Z) = |Z - 2|²` the equilibrium measure is the area measure of the disc `B̄_1(2)`, and
`B̄_1(2) ∪ [-1, 1]` is a local droplet with a double point at `0` outside the support.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

open AKMW.Potential

theorem segField_eq : segField = fun z ↦ ((‖z - 2‖ ^ 2 : ℝ) : EReal) := rfl

theorem contDiff_norm_sub_two_sq : ContDiff ℝ 2 fun z : ℂ ↦ ‖z - 2‖ ^ 2 :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

theorem isC2On_segField : IsC2On segField univ :=
  isC2On_coe isOpen_univ contDiff_norm_sub_two_sq.contDiffOn

theorem fieldLap_segField (z : ℂ) : fieldLap segField z = 1 := by
  rw [segField_eq, fieldLap_coe, TauCeti.laplacian_norm_sub_sq, Complex.finrank_real_complex]
  norm_num

theorem isFreePotential_segField : IsFreePotential segField where
  ne_bot z := EReal.coe_ne_bot _
  lsc := (continuous_coe_real_ereal.comp
    contDiff_norm_sub_two_sq.continuous).lowerSemicontinuous
  finite_open := ⟨univ, isOpen_univ, univ_nonempty, fun _ _ ↦ EReal.coe_ne_top _⟩
  growth := by
    refine one_lt_liminf_div_log _ ?_
    have h1 : ∀ᶠ z : ℂ in cocompact ℂ, 8 ≤ ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 8
    filter_upwards [eventually_two_log_sq_le, h1] with z hz h8
    refine ⟨hz, EReal.coe_le_coe_iff.2 ?_⟩
    have h2 : ‖z‖ - 2 ≤ ‖z - 2‖ := by
      have := norm_sub_norm_le z 2
      simpa using this
    nlinarith

/-- The area measure of the disc `B̄_1(2)` satisfies the variational conditions on every set. -/
theorem isEquilibrium_segField {E : Set ℂ} (hE : closedBall (2 : ℂ) 1 ⊆ E) :
    IsEquilibrium E segField (area.restrict (closedBall 2 1)) := by
  have hmass : area (closedBall (2 : ℂ) 1) = 1 := by
    rw [area_closedBall _ zero_le_one]; norm_num
  have : IsProbabilityMeasure (area.restrict (closedBall (2 : ℂ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, hmass]⟩
  have hsub : closedBall (2 : ℂ) 1 ⊆ closedBall 0 3 := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_zero_right, Complex.norm_two]
    norm_num
  have hle := smul_area_restrict_le hsub 1
  rw [one_smul, one_mul] at hle
  have hU : ∀ z : ℂ, ∫ w, Real.log ‖z - w‖ ∂area.restrict (closedBall 2 1) =
      if 1 ≤ ‖z - 2‖ then Real.log ‖z - 2‖ else (‖z - 2‖ ^ 2 - 1) / 2 := by
    intro z
    rw [integral_log_norm_sub_closedBall z 2 one_pos]
    simp
  refine isEquilibrium_of_variational (R := 3) (k := ENNReal.ofReal Real.pi⁻¹)
    (fun z ↦ EReal.coe_ne_bot _) isFreePotential_segField.lsc ENNReal.ofReal_ne_top hle ?_ 1
    ?_ ?_
  · refine le_antisymm ((measure_mono (compl_subset_compl.2 hE)).trans ?_) zero_le
    rw [Measure.restrict_apply' measurableSet_closedBall, compl_inter_self, measure_empty]
  · intro z _
    refine EReal.coe_le_coe_iff.2 ?_
    rw [hU]
    split_ifs with h
    · have h0 : 0 < ‖z - 2‖ := one_pos.trans_le h
      have h1 := Real.log_le_sub_one_of_pos (pow_pos h0 2)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    · linarith
  · refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hz
    refine congrArg Real.toEReal ?_
    rw [hU]
    split_ifs with h
    · rw [le_antisymm hz h, Real.log_one]; norm_num
    · ring

theorem support_area_closedBall :
    (area.restrict (closedBall (2 : ℂ) 1)).support = closedBall 2 1 := by
  have h := support_smul_area_restrict (S := closedBall (2 : ℂ) 1) isClosed_closedBall
    (by rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]) one_ne_zero
  rwa [one_smul] at h

theorem freeSetting_segment :
    FreeSetting segField (area.restrict (closedBall 2 1)) (closedBall 2 1) where
  potential := isFreePotential_segField
  equilibrium := isEquilibrium_segField (subset_univ _)
  droplet := support_area_closedBall.symm
  smooth := ⟨univ, subset_univ _, isC2On_segField⟩

/-- The real axis has area zero. -/
theorem volume_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  have h : LinearMap.ker Complex.imLm ≠ ⊤ := by
    intro h
    have h1 : I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
    simp at h1
  exact Measure.addHaar_submodule volume _ h

theorem segSet_ae_eq : segSet =ᵐ[area] closedBall (2 : ℂ) 1 := by
  have h0 : area ((fun x : ℝ ↦ (x : ℂ)) '' Icc (-1) 1) = 0 := by
    have h1 : (fun x : ℝ ↦ (x : ℂ)) '' Icc (-1) 1 ⊆ {z : ℂ | z.im = 0} := by
      rintro _ ⟨x, -, rfl⟩
      simp
    rw [area, smul_apply, measure_mono_null h1 volume_im_eq_zero, smul_zero]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 h0)

theorem isCompact_segSet : IsCompact segSet :=
  (isCompact_closedBall _ _).union (isCompact_Icc.image continuous_ofReal)

theorem localDroplet_segment :
    LocalDroplet segField (area.restrict (closedBall 2 1)) segSet where
  compact := isCompact_segSet
  area_pos := by
    rw [measure_congr segSet_ae_eq, area_closedBall _ zero_le_one]; norm_num
  smooth := ⟨univ, subset_univ _, isC2On_segField⟩
  nonneg := .of_forall fun z ↦ by rw [fieldLap_segField]; exact zero_le_one
  density := by
    have h : (fun z ↦ ENNReal.ofReal (fieldLap segField z)) = 1 := by
      funext z
      rw [fieldLap_segField, ENNReal.ofReal_one, Pi.one_apply]
    rw [h, withDensity_one, Measure.restrict_congr_set segSet_ae_eq]
  equilibrium := isEquilibrium_segField subset_union_left

/-- Near `0` the set is the real axis. -/
theorem mem_segSet_iff_of_mem_ball {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    z ∈ segSet ↔ z.im = 0 := by
  rw [mem_ball_zero_iff] at hz
  have h1 : z ∉ closedBall (2 : ℂ) 1 := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le]
    have := norm_sub_norm_le (2 : ℂ) z
    rw [Complex.norm_two] at this
    linarith
  rw [segSet, mem_union, or_iff_right h1]
  constructor
  · rintro ⟨x, -, rfl⟩
    simp
  · intro h
    have h2 : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h])
    refine ⟨z.re, ?_, h2⟩
    exact abs_le.1 ((abs_re_le_norm z).trans (hz.le.trans hr))

theorem ball_sdiff_segSet {r : ℝ} (hr : r ≤ 1) :
    ball (0 : ℂ) r \ segSet = (ball 0 r ∩ {z | 0 < z.im}) ∪ (ball 0 r ∩ {z | z.im < 0}) := by
  ext z
  rw [Set.mem_sdiff, ← inter_union_distrib_left, mem_inter_iff]
  refine and_congr_right fun hz ↦ ?_
  rw [mem_segSet_iff_of_mem_ball hr hz]
  exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim (fun h ↦ h.ne') fun h ↦ h.ne⟩

theorem isDoublePoint_segSet : IsDoublePoint segSet 0 := by
  refine ⟨1, one_pos, _, _, ball_sdiff_segSet le_rfl, ?_, (halfDisc_upper one_pos).1,
    (halfDisc_lower one_pos).1, (halfDisc_upper one_pos).2, (halfDisc_lower one_pos).2⟩
  exact disjoint_left.2 fun z h1 h2 ↦ lt_asymm (show 0 < z.im from h1.2) h2.2

theorem interior_segSet_inter {r : ℝ} (hr : r ≤ 1) : interior segSet ∩ ball (0 : ℂ) r = ∅ := by
  have ho : IsOpen (interior segSet ∩ ball (0 : ℂ) r) := isOpen_interior.inter isOpen_ball
  refine (ho.measure_eq_zero_iff volume).1 (measure_mono_null ?_ volume_im_eq_zero)
  exact fun z hz ↦ (mem_segSet_iff_of_mem_ball hr hz.2).1 (interior_subset hz.1)

theorem gibbs_segSet (N : ℕ) :
    gibbs (segSet.indicator (expWeight segField N)) N =
      gibbs ((closedBall (2 : ℂ) 1).indicator (expWeight segField N)) N :=
  gibbs_congr (indicator_ae_eq_of_ae_eq_set segSet_ae_eq) N

end AKMW.Examples

end
