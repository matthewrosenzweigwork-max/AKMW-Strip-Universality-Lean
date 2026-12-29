module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import AKMW.Lib.Geometry.Coord

/-!
# Regular analytic arcs are graphs (669-670)

If `G` is holomorphic near `0`, `Im G(0) = 0` and `G'(0) = -i k` with `k > 0`, then `{Im G = 0}` is
near `0` the graph `x = F(y)` of a real analytic function with `F(0) = F'(0) = 0`, and
`{Im G > 0}` lies to the left of it.
-/

open Filter Topology Set Metric Complex
open scoped ContDiff

public section

namespace AKMW.Geometry

theorem exists_analytic_graph {G : ℂ → ℂ} {k : ℝ} (hG : AnalyticAt ℂ G 0) (h0 : (G 0).im = 0)
    (hk : 0 < k) (hd : deriv G 0 = -(I * k)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧ ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ →
      (0 < (G w).im ↔ w.re < F w.im) ∧ ((G w).im < 0 ↔ F w.im < w.re) := by
  set j : ℝ × ℝ →L[ℝ] ℂ :=
    (ofRealCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) + (I • ofRealCLM) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ
    with hj
  have hjv : ∀ v : ℝ × ℝ, j v = v.2 + v.1 * I := fun v ↦ by simp [hj, mul_comm]
  set g : ℝ × ℝ → ℝ := fun v ↦ (G (j v)).im with hg
  have hj0 : j 0 = 0 := map_zero j
  have hc : ContDiffAt ℝ ω g 0 := by
    have h1 : ContDiffAt ℝ ω G (j 0) := by
      rw [hj0]; exact hG.contDiffAt.restrict_scalars ℝ
    exact imCLM.contDiff.contDiffAt.comp 0 (h1.comp 0 j.contDiff.contDiffAt)
  have hgd : HasFDerivAt g
      (imCLM ∘L ((deriv G 0 • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) ∘L j) 0 := by
    have h1 : HasFDerivAt G ((deriv G 0 • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) (j 0) := by
      rw [hj0]
      have h2 := hG.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      convert! h2 using 1
      ext; simp [mul_comm]
    exact imCLM.hasFDerivAt.comp 0 (h1.comp 0 j.hasFDerivAt)
  have e1 : ∀ v : ℝ × ℝ, fderiv ℝ g 0 v = -(k * v.2) := by
    intro v
    rw [hgd.fderiv]
    simp [hjv, hd]
  have hinv : (fderiv ℝ g 0 ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-k) (by linarith)), ?_⟩
    ext
    simp [e1]
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  set F := hc.implicitFunction hn hinv with hF
  have hF0 : F 0 = 0 := hc.implicitFunction_apply_self hn hinv
  have hFan : AnalyticAt ℝ F 0 := (hc.contDiffAt_implicitFunction hn hinv).analyticAt
  have hFd : deriv F 0 = 0 := by
    have h1 := (hc.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt.hasDerivAt.deriv
    change deriv F 0 = _ at h1
    rw [h1]
    simp [e1]
  have hiff := hc.eventually_apply_eq_iff_implicitFunction hn hinv
  have hg0 : g 0 = 0 := by simp only [hg, hj0]; exact h0
  rw [hg0] at hiff
  have hda : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ G w ∧ (deriv G w).im < 0 := by
    refine hG.eventually_analyticAt.and ?_
    have h1 : ContinuousAt (fun w ↦ (deriv G w).im) 0 :=
      continuous_im.continuousAt.comp hG.deriv.continuousAt
    exact h1.eventually_lt_const (by simp [hd, hk])
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff.1 hda
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff.1 hiff
  obtain ⟨ρ₃, hρ₃, h3⟩ := Metric.eventually_nhds_iff.1
    (hFan.continuousAt.eventually (Metric.ball_mem_nhds (F 0)
      (by positivity : 0 < min (ρ₁ / 2) ρ₂)))
  refine ⟨F, hFan, hF0, hFd, min (min (ρ₁ / 2) ρ₂) ρ₃, by positivity, fun w hw ↦ ?_⟩
  have hre := (abs_re_le_norm w).trans_lt hw
  have him := (abs_im_le_norm w).trans_lt hw
  have a1 : |F w.im| < min (ρ₁ / 2) ρ₂ := by
    have := h3 (y := w.im) (by rw [Real.dist_eq, sub_zero]; exact him.trans_le (min_le_right _ _))
    rwa [hF0, Real.dist_eq, sub_zero] at this
  have a2 : |w.im| < min (ρ₁ / 2) ρ₂ := him.trans_le (min_le_left _ _)
  have a3 : |w.re| < min (ρ₁ / 2) ρ₂ := hre.trans_le (min_le_left _ _)
  have hsm : ∀ t ∈ Ioo (-(ρ₁ / 2)) (ρ₁ / 2), dist (t + w.im * I : ℂ) 0 < ρ₁ := by
    intro t ht
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h4 : |t| < ρ₁ / 2 := abs_lt.2 ht
    have h5 := a2.trans_le (min_le_left _ _)
    simpa using (add_lt_add h4 h5).trans_eq (by ring)
  have hanti : StrictAntiOn (fun t : ℝ ↦ (G (t + w.im * I)).im) (Ioo (-(ρ₁ / 2)) (ρ₁ / 2)) := by
    have hder : ∀ t ∈ Ioo (-(ρ₁ / 2)) (ρ₁ / 2),
        HasDerivAt (fun t : ℝ ↦ (G (t + w.im * I)).im) (deriv G (t + w.im * I)).im t := by
      intro t ht
      have h4 : HasDerivAt G (deriv G (t + w.im * I)) ((t : ℂ) + w.im * I) :=
        (h1 (hsm t ht)).1.differentiableAt.hasDerivAt
      have h5 : HasDerivAt (fun z : ℂ ↦ G (z + w.im * I)) (deriv G (t + w.im * I)) (t : ℂ) :=
        h4.comp_add_const _ _
      have h6 := h5.comp_ofReal
      exact imCLM.hasFDerivAt.comp_hasDerivAt t h6
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hder t ht).deriv]
    exact (h1 (hsm t ht)).2
  have b1 : F w.im ∈ Ioo (-(ρ₁ / 2)) (ρ₁ / 2) := abs_lt.1 (a1.trans_le (min_le_left _ _))
  have b2 : w.re ∈ Ioo (-(ρ₁ / 2)) (ρ₁ / 2) := abs_lt.1 (a3.trans_le (min_le_left _ _))
  have b3 : (G (F w.im + w.im * I)).im = 0 := by
    have h4 := (h2 (y := (w.im, F w.im)) (by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨a2.trans_le (min_le_right _ _), a1.trans_le (min_le_right _ _)⟩)).2 rfl
    simpa only [hg, hjv] using h4
  have c1 := hanti.lt_iff_gt b1 b2
  have c2 := hanti.lt_iff_gt b2 b1
  simp only [b3, re_add_im] at c1 c2
  exact ⟨c1, c2⟩

end AKMW.Geometry

end
