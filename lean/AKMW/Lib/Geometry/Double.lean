module

public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import AKMW.Defs.IsDoublePoint
public import AKMW.Lib.Geometry.Graph
public import AKMW.Lib.Geometry.Uniform

/-!
# The two analytic arcs at a double point (665-676)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p : ℂ}

/-- A holomorphic function with real value at `p` is in the upper half plane at `p + t v`, for
small `t > 0`, if its derivative maps `v` there. -/
theorem eventually_im_pos {d : ℂ → ℂ} {c v : ℂ} (hd : HasDerivAt d c p) (h0 : (d p).im = 0)
    (hv : 0 < (c * v).im) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (d (p + t * v)).im := by
  have h1 : HasDerivAt (fun t : ℝ ↦ d (p + t * v)) (c * v) 0 := by
    have h2 : HasDerivAt (fun z : ℂ ↦ p + z * v) v ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id (((0 : ℝ)) : ℂ)).mul_const v).const_add p
    have h3 : HasDerivAt d c (p + ((0 : ℝ) : ℂ) * v) := by simpa using hd
    have h4 := HasDerivAt.comp ((0 : ℝ) : ℂ) (h := fun z : ℂ ↦ p + z * v) h3 h2
    exact h4.comp_ofReal
  have h4 : HasDerivAt (fun t : ℝ ↦ (d (p + t * v)).im) (c * v).im 0 :=
    imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 h4).mono_left
    (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun t ht ↦ ne_of_gt ht)
  filter_upwards [h5.eventually (lt_mem_nhds hv), self_mem_nhdsWithin] with t h6 ht
  have ht : 0 < t := ht
  simp only [zero_add, ofReal_zero, zero_mul, add_zero, h0, sub_zero, smul_eq_mul] at h6
  exact pos_of_mul_pos_right h6 (inv_nonneg.2 ht.le)

/-- (667-669) If two half planes `Im (c v) > 0` are disjoint, their boundary lines coincide and
they are opposite. -/
theorem exists_eq_neg_mul {c₁ c₂ : ℂ} (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0)
    (h : ∀ v, 0 < (c₁ * v).im → ¬ 0 < (c₂ * v).im) : ∃ k : ℝ, 0 < k ∧ c₂ = -(k * c₁) := by
  set κ := c₂ / c₁ with hκ
  have hc : c₂ = κ * c₁ := by rw [hκ]; field_simp
  have key : ∀ x : ℝ, x * κ.im + κ.re ≤ 0 := by
    intro x
    have h3 := h ((x + I) / c₁) (by rw [mul_div_cancel₀ _ h1]; simp)
    rw [hc, mul_assoc, mul_div_cancel₀ _ h1, not_lt] at h3
    simp only [mul_im, add_im, ofReal_im, I_im, add_re, ofReal_re, I_re] at h3
    linarith
  have him : κ.im = 0 := by
    by_contra hne
    have := key ((1 - κ.re) / κ.im)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have hre : κ.re ≤ 0 := by simpa using key 0
  have hκ0 : κ ≠ 0 := div_ne_zero h2 h1
  have hre0 : κ.re ≠ 0 := fun h0 ↦ hκ0 (Complex.ext h0 him)
  refine ⟨-κ.re, by have := lt_of_le_of_ne hre hre0; linarith, ?_⟩
  rw [hc]
  have : κ = (κ.re : ℂ) := Complex.ext rfl (by simpa using him)
  push_cast
  linear_combination c₁ * this

/-- A regular boundary point in terms of a chart with nonzero derivative. -/
theorem exists_chart {U : Set ℂ} (h : IsRegularBoundaryPoint U p) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d p ∧ (d p).im = 0 ∧ deriv d p ≠ 0 ∧
      ∀ᶠ Z in 𝓝 p, (Z ∈ U ↔ 0 < (d Z).im) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := h
  refine ⟨d, h2.analyticAt (d.open_source.mem_nhds h1), h3,
    TauCeti.deriv_ne_zero_of_injOn h2 d.open_source d.injOn h1, ?_⟩
  filter_upwards [d.open_source.mem_nhds h1] with Z hZ
  have := Set.ext_iff.1 h4 Z
  simpa [hZ] using this

/-- (667-672) Near a double point, in a suitable frame, `D` is the region between two analytic
graphs `x = F₁(y)` and `x = F₂(y)`, `F₁ ≤ F₂`, tangent to the vertical at the tip. -/
theorem doublePoint_structure (h : IsDoublePoint D p) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∃ F₁ F₂ : ℝ → ℝ, AnalyticAt ℝ F₁ 0 ∧ AnalyticAt ℝ F₂ 0 ∧
      F₁ 0 = 0 ∧ F₂ 0 = 0 ∧ deriv F₁ 0 = 0 ∧ deriv F₂ 0 = 0 ∧
      (∀ᶠ y in 𝓝 0, F₁ y ≤ F₂ y) ∧ ∃ ρ > 0,
        ∀ w : ℂ, ‖w‖ < ρ → (p + τ * w ∈ D ↔ F₁ w.im ≤ w.re ∧ w.re ≤ F₂ w.im) := by
  obtain ⟨r, hr, U₁, U₂, hU, hdisj, -, -, hR₁, hR₂⟩ := h
  obtain ⟨d₁, a1, a2, a3, a4⟩ := exists_chart hR₁
  obtain ⟨d₂, b1, b2, b3, b4⟩ := exists_chart hR₂
  obtain ⟨k, hk, hc⟩ := exists_eq_neg_mul a3 b3 fun v hv1 hv2 ↦ by
    have hT : Tendsto (fun t : ℝ ↦ p + t * v) (𝓝[>] 0) (𝓝 p) := by
      have : ContinuousAt (fun t : ℝ ↦ p + (t : ℂ) * v) 0 := by fun_prop
      have h2 := this.tendsto
      simp only [ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h1, h2⟩, h3, h4⟩ := (((eventually_im_pos a1.differentiableAt.hasDerivAt a2 hv1).and
      (eventually_im_pos b1.differentiableAt.hasDerivAt b2 hv2)).and
      ((hT.eventually a4).and (hT.eventually b4))).exists
    exact hdisj.le_bot ⟨h3.2 h1, h4.2 h2⟩
  set c := deriv d₁ p with hcdef
  have hn : 0 < ‖c‖ := norm_pos_iff.2 a3
  have hnc : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set τ : ℂ := -(I * ‖c‖) / c with hτ
  have hcτ : c * τ = -(I * ‖c‖) := by rw [hτ]; field_simp
  have hτ1 : ‖τ‖ = 1 := by
    rw [hτ, norm_div, norm_neg, norm_mul, norm_I, one_mul, Complex.norm_real, norm_norm,
      div_self hn.ne']
  have hcomp : ∀ (d : ℂ → ℂ), AnalyticAt ℂ d p → AnalyticAt ℂ (fun w ↦ d (p + τ * w)) 0 ∧
      deriv (fun w ↦ d (p + τ * w)) 0 = deriv d p * τ := by
    intro d hd
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ p + τ * w) 0 := by fun_prop
    have hd' : AnalyticAt ℂ d (p + τ * 0) := by simpa using hd
    refine ⟨AnalyticAt.fun_comp hd' h1, ?_⟩
    have h2 : HasDerivAt (fun w : ℂ ↦ p + τ * w) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul τ).const_add p
    have h3 := (HasDerivAt.comp (0 : ℂ) (h := fun w : ℂ ↦ p + τ * w)
      hd'.differentiableAt.hasDerivAt h2).deriv
    simpa [Function.comp_def] using h3
  obtain ⟨F₁, f1, f2, f3, ρ₁, hρ₁, f4⟩ := exists_analytic_graph (hcomp d₁ a1).1 (by simpa using a2)
    hn (by rw [(hcomp d₁ a1).2, hcτ])
  obtain ⟨F₂, g1, g2, g3, ρ₂, hρ₂, g4⟩ := exists_analytic_graph (hcomp d₂ b1).1.neg
    (by simpa using b2) (mul_pos hk hn) (by
      rw [deriv.neg, (hcomp d₂ b1).2, hc]
      push_cast; linear_combination (k : ℂ) * hcτ)
  have hT : Tendsto (fun w : ℂ ↦ p + τ * w) (𝓝 0) (𝓝 p) := by
    have : ContinuousAt (fun w : ℂ ↦ p + τ * w) 0 := by fun_prop
    simpa [ContinuousAt] using this
  obtain ⟨ρ₃, hρ₃, h5⟩ := Metric.eventually_nhds_iff.1 (((hT.eventually a4).and
    (hT.eventually b4)).and (hT.eventually (ball_mem_nhds p hr)))
  have hloc : ∀ w : ℂ, ‖w‖ < min (min ρ₁ ρ₂) ρ₃ → p + τ * w ∈ ball p r ∧
      (p + τ * w ∈ U₁ ↔ w.re < F₁ w.im) ∧ (p + τ * w ∈ U₂ ↔ F₂ w.im < w.re) := by
    intro w hw
    obtain ⟨⟨e1, e2⟩, e3⟩ := h5 (y := w) (by
      rw [dist_zero_right]; exact hw.trans_le (min_le_right _ _))
    have i1 := (f4 w (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1
    have i2 := (g4 w (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2
    simp only [Pi.neg_apply, neg_im, neg_lt_zero] at i2
    exact ⟨e3, e1.trans i1, e2.trans i2⟩
  have hρ : 0 < min (min ρ₁ ρ₂) ρ₃ := by positivity
  refine ⟨τ, hτ1, F₁, F₂, f1, g1, f2, g2, f3, g3, ?_, min (min ρ₁ ρ₂) ρ₃, hρ, fun w hw ↦ ?_⟩
  · have hc : ContinuousAt (fun y ↦ ‖(((F₁ y + F₂ y) / 2 : ℝ) : ℂ) + y * I‖) 0 := by
      have k1 := f1.continuousAt
      have k2 := g1.continuousAt
      fun_prop
    have h0 : ‖(((F₁ 0 + F₂ 0) / 2 : ℝ) : ℂ) + (0 : ℝ) * I‖ < min (min ρ₁ ρ₂) ρ₃ := by
      rw [f2, g2]; simpa using hρ
    filter_upwards [hc.eventually_lt_const h0] with y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨-, i1, i2⟩ := hloc _ hy
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at i1 i2
    exact hdisj.le_bot ⟨i1.2 (by linarith), i2.2 (by linarith)⟩
  obtain ⟨e3, i1, i2⟩ := hloc w hw
  have hD : p + τ * w ∈ D ↔ ¬ (p + τ * w ∈ U₁ ∪ U₂) := by
    rw [← hU]
    simp [e3]
  rw [hD, mem_union, not_or, i1, i2, not_lt, not_lt]

end AKMW.Geometry

end
