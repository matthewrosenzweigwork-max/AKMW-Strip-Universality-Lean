module

public import AKMW.Defs.IsJordanDomain
public import AKMW.Defs.IsRegularBoundaryPoint
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Convex

/-!
# Jordan domains and regular boundary points used by the examples
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

/-- A bounded nonempty open convex set is a Jordan domain. -/
theorem isJordanDomain_of_convex {U : Set ℂ} (hc : Convex ℝ U) (ho : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) : IsJordanDomain U :=
  ⟨ho, hc.isConnected hne, hb,
    TauCeti.isJordanCurve_frontier_of_convex hc (by rwa [ho.interior_eq]) hb⟩

/-- A half disc about `0` in the upper or lower half plane is a Jordan domain with `0` as a
regular boundary point. -/
theorem halfDisc_upper {r : ℝ} (hr : 0 < r) :
    IsJordanDomain (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ∧
      IsRegularBoundaryPoint (ball (0 : ℂ) r ∩ {z | 0 < z.im}) 0 := by
  constructor
  · refine isJordanDomain_of_convex ((convex_ball _ _).inter (convex_halfSpace_im_gt 0))
      (isOpen_ball.inter (isOpen_lt continuous_const continuous_im)) ⟨(r / 2 : ℝ) * I, ?_, ?_⟩
      (isBounded_ball.subset inter_subset_left)
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    · simp [hr]
  · refine ⟨(Homeomorph.refl ℂ).toOpenPartialHomeomorph.restrOpen (ball 0 r) isOpen_ball, ?_, ?_,
      ?_, ?_⟩
    · simpa using hr
    · exact differentiable_id.differentiableOn
    · simp
    · ext z
      simp

theorem halfDisc_lower {r : ℝ} (hr : 0 < r) :
    IsJordanDomain (ball (0 : ℂ) r ∩ {z | z.im < 0}) ∧
      IsRegularBoundaryPoint (ball (0 : ℂ) r ∩ {z | z.im < 0}) 0 := by
  constructor
  · refine isJordanDomain_of_convex ((convex_ball _ _).inter (convex_halfSpace_im_lt 0))
      (isOpen_ball.inter (isOpen_lt continuous_im continuous_const)) ⟨-((r / 2 : ℝ) * I), ?_, ?_⟩
      (isBounded_ball.subset inter_subset_left)
    · rw [mem_ball_zero_iff, norm_neg, norm_mul, Complex.norm_real, norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simp [hr]
  · refine ⟨(Homeomorph.neg ℂ).toOpenPartialHomeomorph.restrOpen (ball 0 r) isOpen_ball, ?_, ?_,
      ?_, ?_⟩
    · simpa using hr
    · exact differentiable_id.neg.differentiableOn
    · simp
    · ext z
      simp

/-- A small disc about `0` cut by the disc `ball a ‖a‖`, whose circle passes through `0`, is a
Jordan domain with `0` as a regular boundary point. -/
theorem lens {a : ℂ} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) (hra : r ≤ ‖a‖) :
    IsJordanDomain (ball (0 : ℂ) r ∩ ball a ‖a‖) ∧
      IsRegularBoundaryPoint (ball (0 : ℂ) r ∩ ball a ‖a‖) 0 := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  constructor
  · refine isJordanDomain_of_convex ((convex_ball _ _).inter (convex_ball _ _))
      (isOpen_ball.inter isOpen_ball) ⟨((r / (2 * ‖a‖) : ℝ) : ℂ) * a, ?_, ?_⟩
      (isBounded_ball.subset inter_subset_left)
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖a‖) * ‖a‖ = r / 2 := by field_simp
      linarith
    · have ht : r / (2 * ‖a‖) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have ht0 : 0 < r / (2 * ‖a‖) := by positivity
      rw [mem_ball, dist_eq_norm,
        show ((r / (2 * ‖a‖) : ℝ) : ℂ) * a - a = ((r / (2 * ‖a‖) - 1 : ℝ) : ℂ) * a by
          push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      nlinarith
  · have hden : ∀ z ∈ ball (0 : ℂ) r, 2 * a - z ≠ 0 := by
      intro z hz h
      rw [sub_eq_zero] at h
      rw [mem_ball_zero_iff, ← h, norm_mul, Complex.norm_two] at hz
      linarith
    have hIz : ∀ z ∈ ball (0 : ℂ) r, I * z / (2 * a - z) + I ≠ 0 := by
      intro z hz
      have h := hden z hz
      have h1 : I * z / (2 * a - z) + I = 2 * a * I / (2 * a - z) := by
        field_simp
        ring
      rw [h1]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) I_ne_zero) h
    have hinv : ∀ z ∈ ball (0 : ℂ) r,
        2 * a * (I * z / (2 * a - z)) / (I * z / (2 * a - z) + I) = z := by
      intro z hz
      have h := hden z hz
      rw [div_eq_iff (hIz z hz)]
      field_simp
      ring
    let T : Set ℂ := {w | w + I ≠ 0} ∩ (fun w ↦ 2 * a * w / (w + I)) ⁻¹' ball 0 r
    have hT : IsOpen T := by
      refine ContinuousOn.isOpen_inter_preimage ?_
        (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const) isOpen_ball
      exact (continuousOn_const.mul continuousOn_id).div
        (continuousOn_id.add continuousOn_const) fun w hw ↦ hw
    have hcont : ContinuousOn (fun z ↦ I * z / (2 * a - z)) (ball (0 : ℂ) r) :=
      (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) hden
    have hsolve : ∀ w ∈ T, I * (2 * a * w / (w + I)) / (2 * a - 2 * a * w / (w + I)) = w := by
      intro w hw
      have h1 : w + I ≠ 0 := hw.1
      have h2 : 2 * a - 2 * a * w / (w + I) = 2 * a * I / (w + I) := by
        field_simp
        ring
      rw [h2]
      field_simp
    let d : OpenPartialHomeomorph ℂ ℂ :=
      { toFun := fun z ↦ I * z / (2 * a - z)
        invFun := fun w ↦ 2 * a * w / (w + I)
        source := ball 0 r
        target := T
        map_source' := fun z hz ↦ ⟨hIz z hz, by
          rw [mem_preimage, hinv z hz]; exact hz⟩
        map_target' := fun w hw ↦ hw.2
        left_inv' := hinv
        right_inv' := hsolve
        open_source := isOpen_ball
        open_target := hT
        continuousOn_toFun := hcont
        continuousOn_invFun := (continuousOn_const.mul continuousOn_id).div
          (continuousOn_id.add continuousOn_const) fun w hw ↦ hw.1 }
    refine ⟨d, mem_ball_self hr, ?_, by simp [d], ?_⟩
    · change DifferentiableOn ℂ (fun z ↦ I * z / (2 * a - z)) (ball 0 r)
      fun_prop (disch := assumption)
    · ext z
      change z ∈ ball (0 : ℂ) r ∩ (ball 0 r ∩ ball a ‖a‖) ↔
        z ∈ ball (0 : ℂ) r ∩ {z | 0 < (I * z / (2 * a - z)).im}
      refine and_congr_right fun hz ↦ ?_
      rw [mem_inter_iff, and_iff_right hz]
      change dist z a < ‖a‖ ↔ 0 < (I * z / (2 * a - z)).im
      rw [dist_eq_norm]
      have h := hden z hz
      have hpos : 0 < normSq (2 * a - z) := normSq_pos.2 h
      have h1 : (I * z / (2 * a - z)).im =
          (‖a‖ ^ 2 - ‖z - a‖ ^ 2) / normSq (2 * a - z) := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.div_im]
        rw [← sub_div]
        congr 1
        simp [normSq_apply]
        ring
      rw [h1, div_pos_iff_of_pos_right hpos, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

end AKMW.Examples

end
