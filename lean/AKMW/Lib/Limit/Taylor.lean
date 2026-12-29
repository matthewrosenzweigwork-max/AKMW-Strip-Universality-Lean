module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.RealDeriv
public import AKMW.Defs.FieldLap
public import AKMW.Defs.HN
public import AKMW.Defs.IsC2On

/-!
# Second order Taylor expansion with uniform remainder

For a real function `f` of class `C²` near `a` whose second derivative oscillates by at most `ε`
on `ball a r`, the remainder is at most `ε |k|²`; the quadratic part is
`Re (∂² f k²) + Δ f |k|²`.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Limit

theorem taylor_two {f : ℂ → ℝ} {a : ℂ} {r ε : ℝ}
    (hf : ∀ w ∈ ball a r, ContDiffAt ℝ 2 f w)
    (h : ∀ w ∈ ball a r, ‖fderiv ℝ (fderiv ℝ f) w - fderiv ℝ (fderiv ℝ f) a‖ ≤ ε)
    {k : ℂ} (hk : ‖k‖ < r) :
    |f (a + k) - f a - fderiv ℝ f a k - fderiv ℝ (fderiv ℝ f) a k k / 2| ≤ ε * ‖k‖ ^ 2 := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hk
  have ha : a ∈ ball a r := mem_ball_self hr
  have hε : 0 ≤ ε := (ContinuousLinearMap.opNorm_nonneg _).trans (h a ha)
  set L := fderiv ℝ (fderiv ℝ f) a with hL
  have hsymm : ∀ u v, L u v = L v u := fun u v ↦
    ((hf a ha).isSymmSndFDerivAt (by simp)).eq u v
  have hd1 : ∀ w ∈ ball a r, HasFDerivAt f (fderiv ℝ f w) w := fun w hw ↦
    ((hf w hw).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : ∀ w ∈ ball a r, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w := fun w hw ↦
    (((hf w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hG : ∀ w ∈ ball a r, ‖fderiv ℝ f w - fderiv ℝ f a - L (w - a)‖ ≤ ε * ‖w - a‖ := fun w hw ↦
    (convex_ball a r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x hx ↦ (hd2 x hx).hasFDerivWithinAt) h ha hw
  let R : ℂ → ℝ := fun w ↦ f w - fderiv ℝ f a (w - a) - L (w - a) (w - a) / 2
  have hR : ∀ w ∈ ball a r, HasFDerivAt R (fderiv ℝ f w - fderiv ℝ f a - L (w - a)) w := by
    intro w hw
    have e1 : HasFDerivAt (fun w ↦ w - a) (ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).sub_const a
    have e2 := (fderiv ℝ f a).hasFDerivAt.comp w e1
    have e3 := (L.hasFDerivAt.comp w e1).clm_apply e1
    have e4 := (((hd1 w hw).sub e2).sub (e3.mul_const (1 / 2 : ℝ)))
    refine (e4.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · ext v
      have e5 : L v w - L v a = L w v - L a v := by rw [hsymm v w, hsymm v a]
      simp
      linarith
    · simp [R]; ring
  have hsub : closedBall a ‖k‖ ⊆ ball a r := closedBall_subset_ball hk
  have hm := (convex_closedBall a ‖k‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := R) (C := ε * ‖k‖) (x := a) (y := a + k)
    (fun x hx ↦ (hR x (hsub hx)).hasFDerivWithinAt)
    (fun x hx ↦ (hG x (hsub hx)).trans (by
      gcongr; simpa [dist_eq_norm] using hx))
    (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  have e : R (a + k) - R a = f (a + k) - f a - fderiv ℝ f a k - L k k / 2 := by
    simp [R]; ring
  rw [← Real.norm_eq_abs, ← e]
  calc _ ≤ _ := hm
    _ = _ := by rw [add_sub_cancel_left]; ring

theorem linear_eq_re (l : ℂ →L[ℝ] ℝ) (k : ℂ) :
    l k = 2 * (((l 1 : ℂ) - I * l I) / 2 * k).re := by
  have : k = k.re • (1 : ℂ) + k.im • I := by simp
  conv_lhs => rw [this, map_add, map_smul, map_smul]
  simp; ring

theorem quadratic_eq_re (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hs : L 1 I = L I 1) (k : ℂ) :
    L k k / 2 = ((((L 1 1 : ℂ) - I * L 1 I) / 2 - I * ((L I 1 - I * L I I) / 2)) / 2 * k ^ 2).re +
      (L 1 1 + L I I) / 4 * ‖k‖ ^ 2 := by
  have hk : k = k.re • (1 : ℂ) + k.im • I := by simp
  have e : L k k = k.re ^ 2 * L 1 1 + 2 * k.re * k.im * L 1 I + k.im ^ 2 * L I I := by
    conv_lhs => rw [hk]
    simp only [map_add, map_smul]
    change k.re * (k.re * L 1 1 + k.im * L I 1) + k.im * (k.re * L 1 I + k.im * L I I) = _
    rw [hs]; ring
  rw [e, ← hs, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]; ring

variable {Q : ℂ → EReal} {U : Set ℂ}

theorem _root_.AKMW.IsC2On.contDiffAt (hU : IsC2On Q U) {w : ℂ} (hw : w ∈ U) :
    ContDiffAt ℝ 2 (fun z ↦ (Q z).toReal) w :=
  hU.2.2.contDiffAt (hU.1.mem_nhds hw)

theorem dz_ofReal {f : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    dz (fun z ↦ (f z : ℂ)) w = ((fderiv ℝ f w 1 : ℂ) - I * fderiv ℝ f w I) / 2 := by
  have h : HasFDerivAt (fun z ↦ (f z : ℂ)) (ofRealCLM.comp (fderiv ℝ f w)) w :=
    ofRealCLM.hasFDerivAt.comp w hf.hasFDerivAt
  simp [dz, h.fderiv]

theorem dz_fieldC (hU : IsC2On Q U) {w : ℂ} (hw : w ∈ U) :
    dz (fieldC Q) w = ((fderiv ℝ (fun z ↦ (Q z).toReal) w 1 : ℂ) -
      I * fderiv ℝ (fun z ↦ (Q z).toReal) w I) / 2 :=
  dz_ofReal ((hU.contDiffAt hw).differentiableAt (by norm_num))

theorem dz_dz_fieldC (hU : IsC2On Q U) {w : ℂ} (hw : w ∈ U) :
    dz (dz (fieldC Q)) w =
      (((fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w 1 1 : ℂ) -
          I * fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w 1 I) / 2 -
        I * ((fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w I 1 -
          I * fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w I I) / 2)) / 2 := by
  set f : ℂ → ℝ := fun z ↦ (Q z).toReal
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
    (((hU.contDiffAt hw).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h1 : ∀ v, HasFDerivAt (fun z ↦ ((fderiv ℝ f z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ (fderiv ℝ f) w).flip v)) w := fun v ↦ by
    have := hd.clm_apply (hasFDerivAt_const v w)
    refine (ofRealCLM.hasFDerivAt.comp w this).congr_fderiv ?_
    ext; simp
  have h2 : HasFDerivAt (fun z ↦ ((fderiv ℝ f z 1 : ℂ) - I * fderiv ℝ f z I) * (1 / 2 : ℂ)) _ w :=
    ((h1 1).sub ((h1 I).const_mul I)).mul_const (1 / 2 : ℂ)
  have he : dz (fieldC Q) =ᶠ[𝓝 w]
      fun z ↦ ((fderiv ℝ f z 1 : ℂ) - I * fderiv ℝ f z I) * (1 / 2 : ℂ) := by
    filter_upwards [hU.1.mem_nhds hw] with z hz
    rw [dz_fieldC hU hz]; ring
  rw [dz, he.fderiv_eq, h2.fderiv]
  simp; ring

theorem fieldLap_eq (w : ℂ) : fieldLap Q w =
    (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w 1 1 +
      fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w I I) / 4 := by
  rw [fieldLap, lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem continuousOn_fderiv2 (hU : IsC2On Q U) :
    ContinuousOn (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)) U := fun w hw ↦
  ((((hU.contDiffAt hw).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
    (by norm_num)).continuousAt).continuousWithinAt

theorem continuousOn_fieldLap (hU : IsC2On Q U) : ContinuousOn (fieldLap Q) U := by
  have h := continuousOn_fderiv2 hU
  have : fieldLap Q = fun w ↦ (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w 1 1 +
      fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w I I) / 4 := funext fieldLap_eq
  rw [this]
  fun_prop

end AKMW.Limit

end
