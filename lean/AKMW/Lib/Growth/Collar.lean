module

public import AKMW.Lib.Growth.Estimate
public import AKMW.Lib.Limit.Taylor
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# The collar estimate (paper 1119-1141)

In the unrestricted problem the truncated logarithm vanishes at the points of `D` whose distance to
`∂D` is between `d` and `2d`, if `C₀` is large. The submean inequality is applied to the holomorphic
function `W ↦ P(W) e^{-N (Q(Z)/2 + ∂Q(Z) (W - Z))}` on the disc `B_{s_N}(Z)`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U K : Set ℂ} {B c d s : ℝ} {N : ℕ} {p Z : ℂ}
  {P : Polynomial ℂ}

/-- Taylor's formula to first order on a disc, with a bound on the second derivative (1135). -/
theorem abs_taylor_one_le {q : ℂ → ℝ} (hq : ∀ w ∈ ball Z s, ContDiffAt ℝ 2 q w)
    (hB : ∀ w ∈ ball Z s, ‖fderiv ℝ (fderiv ℝ q) w‖ ≤ B) {W : ℂ} (hW : W ∈ ball Z s) :
    |q W - q Z - fderiv ℝ q Z (W - Z)| ≤ B * ‖W - Z‖ ^ 2 := by
  have hs : 0 < s := pos_of_mem_ball hW
  have hZ : Z ∈ ball Z s := mem_ball_self hs
  have hB0 : 0 ≤ B := (ContinuousLinearMap.opNorm_nonneg _).trans (hB Z hZ)
  have hd1 : ∀ w ∈ ball Z s, HasFDerivAt q (fderiv ℝ q w) w := fun w hw ↦
    ((hq w hw).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : ∀ w ∈ ball Z s, HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) w) w := fun w hw ↦
    (((hq w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h1 : ∀ w ∈ ball Z s, ‖fderiv ℝ q w - fderiv ℝ q Z‖ ≤ B * ‖w - Z‖ := fun w hw ↦
    (convex_ball Z s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ (hd2 x hx).hasFDerivWithinAt) hB hZ hw
  have hsub : closedBall Z ‖W - Z‖ ⊆ ball Z s :=
    closedBall_subset_ball (by rwa [← dist_eq_norm])
  have h2 := (convex_closedBall Z ‖W - Z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := q) (φ := fderiv ℝ q Z) (C := B * ‖W - Z‖) (x := Z) (y := W)
    (fun x hx ↦ (hd1 x (hsub hx)).hasFDerivWithinAt)
    (fun x hx ↦ (h1 x (hsub hx)).trans (by
      gcongr; simpa [dist_eq_norm] using hx))
    (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  rw [← Real.norm_eq_abs]
  calc _ ≤ _ := h2
    _ = _ := by ring

/-- (1127-1133): `s² |P(Z)|² e^{-N Q(Z)} ≤ e^{B/c}` if `B_s(Z) ⊆ D ∩ U` and `N s² = 1/c`. -/
theorem collar_le (hC : IsC2On Q U) (hs : 0 < s) (hNs : N * s ^ 2 = c⁻¹)
    (hDb : ball Z s ⊆ D) (hUb : ball Z s ⊆ U)
    (hB : ∀ w ∈ ball Z s, ‖fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w‖ ≤ B)
    (hP : ∫⁻ W in D, ‖P.eval W‖ₑ ^ 2 * expWeight Q N W ∂area ≤ 1) :
    s ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (Q Z).toReal)) ≤ Real.exp (B / c) := by
  set q : ℂ → ℝ := fun z ↦ (Q z).toReal with hq
  have hB0 : 0 ≤ B := (ContinuousLinearMap.opNorm_nonneg _).trans (hB Z (mem_ball_self hs))
  set l : ℂ := ((fderiv ℝ q Z 1 : ℂ) - I * fderiv ℝ q Z I) / 2 with hl
  set g : ℂ → ℂ := fun W ↦ P.eval W * exp (-(N * ((q Z : ℂ) / 2 + l * (W - Z)))) with hg
  have hgd : Differentiable ℂ g := P.differentiable.mul (by fun_prop)
  have hgn : ∀ W, ‖g W‖ ^ 2 =
      ‖P.eval W‖ ^ 2 * Real.exp (-(N * (q Z + fderiv ℝ q Z (W - Z)))) := by
    intro W
    rw [hg]
    simp only
    rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_natCast_mul,
      linear_eq_re (fderiv ℝ q Z) (W - Z), ← hl]
    congr 2
    have h1 : (-(N * ((q Z : ℂ) / 2 + l * (W - Z)))).re =
        -(N * (q Z / 2 + (l * (W - Z)).re)) := by
      rw [neg_re, ← ofReal_natCast, re_ofReal_mul, add_re]
      congr 3
      rw [show (q Z : ℂ) / 2 = ((q Z / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [h1]; push_cast; ring
  have hle : ∀ W ∈ ball Z s, ENNReal.ofReal (‖g W‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (B / c)) * (‖P.eval W‖ₑ ^ 2 * expWeight Q N W) := by
    intro W hW
    have hQ : Q W = (q W : EReal) :=
      (EReal.coe_toReal (hC.2.1 W (hUb hW)).1 (hC.2.1 W (hUb hW)).2).symm
    have h1 : expWeight Q N W = ENNReal.ofReal (Real.exp (-(N * q W))) := by
      have := exp_mul_expWeight (N := N) (h := 0) hQ
      simpa using this
    rw [h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hgn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := abs_taylor_one_le (q := q) (fun w hw ↦ IsC2On.contDiffAt hC (hUb hw)) hB hW
    have h3 : N * (B * ‖W - Z‖ ^ 2) ≤ B / c := by
      have h4 : ‖W - Z‖ ^ 2 ≤ s ^ 2 := by
        have : ‖W - Z‖ < s := by rwa [← dist_eq_norm]
        gcongr
      calc N * (B * ‖W - Z‖ ^ 2) ≤ N * (B * s ^ 2) := by gcongr
        _ = B * (N * s ^ 2) := by ring
        _ = B / c := by rw [hNs]; rfl
    have h5 : -(N * (q Z + fderiv ℝ q Z (W - Z))) ≤ B / c + -(N * q W) := by
      have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 (Nat.cast_nonneg (α := ℝ) N)
      linarith
    calc ‖P.eval W‖ ^ 2 * Real.exp (-(N * (q Z + fderiv ℝ q Z (W - Z))))
        ≤ ‖P.eval W‖ ^ 2 * Real.exp (B / c + -(N * q W)) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have hpi := Real.pi_pos
  have hvol : volume.real (ball Z s) = Real.pi * s ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs.le]
    simp [mul_comm]
  have h1 := TauCeti.mul_norm_sq_le_setIntegral_ball (μ := volume) (x := Z) (r := s)
    hgd.differentiableOn hgd.continuous.continuousOn
  have hgi : IntegrableOn (fun W ↦ ‖g W‖ ^ 2) (ball Z s) :=
    ((hgd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall Z s)).mono_set ball_subset_closedBall
  have h2 : ENNReal.ofReal (∫ W in ball Z s, ‖g W‖ ^ 2 ∂area) ≤
      ENNReal.ofReal (Real.exp (B / c)) := by
    have hgi' : IntegrableOn (fun W ↦ ‖g W‖ ^ 2) (ball Z s) area := by
      rw [IntegrableOn, area, Measure.restrict_smul]
      exact hgi.smul_measure ENNReal.ofReal_ne_top
    rw [ofReal_integral_eq_lintegral_ofReal hgi' (.of_forall fun _ ↦ by positivity)]
    calc ∫⁻ W in ball Z s, ENNReal.ofReal (‖g W‖ ^ 2) ∂area
        ≤ ∫⁻ W in ball Z s, ENNReal.ofReal (Real.exp (B / c)) *
            (‖P.eval W‖ₑ ^ 2 * expWeight Q N W) ∂area :=
          setLIntegral_mono' measurableSet_ball hle
      _ = ENNReal.ofReal (Real.exp (B / c)) *
            ∫⁻ W in ball Z s, ‖P.eval W‖ₑ ^ 2 * expWeight Q N W ∂area :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (B / c)) * 1 := by
          gcongr
          exact (lintegral_mono_set hDb).trans hP
      _ = _ := mul_one _
  have h3 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h2
  rw [setIntegral_area, inv_mul_le_iff₀ hpi] at h3
  have h4 := h1.trans h3
  rw [hvol, hgn, sub_self, map_zero, add_zero, mul_assoc] at h4
  have h5 := le_of_mul_le_mul_left h4 hpi
  linarith [h5, mul_assoc (s ^ 2) (‖P.eval Z‖ ^ 2) (Real.exp (-(N * q Z)))]

/-- A disc about a point of `D` that does not reach `∂D` lies in `D` (1125-1126). -/
theorem ball_subset_of_infDist (hZ : Z ∈ D) (hd : s ≤ infDist Z (frontier D)) : ball Z s ⊆ D := by
  intro W hW
  by_contra hcon
  have h1 : ∀ V ∈ ball Z s, V ∉ frontier D := fun V hV hVf ↦ by
    have h2 := infDist_le_dist_of_mem (x := Z) hVf
    rw [mem_ball, dist_comm] at hV
    linarith
  have h3 : ∀ V ∈ ball Z s, V ∈ interior D ∨ V ∈ (closure D)ᶜ := fun V hV ↦ by
    by_cases hVD : V ∈ closure D
    · exact .inl (by_contra fun h4 ↦ h1 V hV ⟨hVD, h4⟩)
    · exact .inr hVD
  have hZs : Z ∈ ball Z s := mem_ball_self (pos_of_mem_ball hW)
  obtain ⟨V, -, hV1, hV2⟩ := (convex_ball Z s).isPreconnected (interior D) (closure D)ᶜ
    isOpen_interior isClosed_closure.isOpen_compl h3
    ⟨Z, hZs, (h3 Z hZs).resolve_right fun h ↦ h (subset_closure hZ)⟩
    ⟨W, hW, (h3 W hW).resolve_left fun h ↦ hcon (interior_subset h)⟩
  exact hV2 (subset_closure (interior_subset hV1))

end AKMW.Growth

end
