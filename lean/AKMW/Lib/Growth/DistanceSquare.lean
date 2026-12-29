module

public import AKMW.Lib.Limit.HalfLine
public import AKMW.Defs.IsStripInterval
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The square of the distance to an interval (paper 1043-1044)

`d_I²` is `C¹`, and its second derivative is `2 · 1_{ℝ \ I}` off the boundary of `I`, hence almost
everywhere.
-/

open MeasureTheory Filter Topology Set Metric

public section

namespace AKMW.Growth

open AKMW.Limit

variable {S : Set ℝ} {x : ℝ}

/-- On `I` the derivative of `d_I²` is `0`. -/
theorem hasDerivAt_dI_sq_of_mem (hx : x ∈ S) : HasDerivAt (fun y ↦ dI S y ^ 2) 0 x := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun y ↦ dI S y ^ 2 - dI S x ^ 2 - (y - x) • (0 : ℝ)) =O[𝓝 x]
      fun y ↦ ‖y - x‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun y ↦ ?_)
    have h2 : dI S y ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hx
    have h3 : 0 ≤ dI S y := infDist_nonneg
    rw [dI_eq_zero hx, smul_zero, sub_zero, zero_pow two_ne_zero, sub_zero, one_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
  refine h1.trans_isLittleO ?_
  have h4 : (fun y : ℝ ↦ y - x) =o[𝓝 x] fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact (tendsto_id.sub_const x).trans (by simp)
  have h5 := h4.norm_left.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ ↦ y - x) (𝓝 x)).norm_left
  simpa [pow_two] using h5

/-- Off `I` the function is quadratic: near `x`, `d_I(y)² = (y - b)²` for a point `b`. -/
theorem exists_eq_sq_of_notMem (hc : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty)
    (hx : x ∉ S) : ∃ b : ℝ, ∀ᶠ y in 𝓝 x, dI S y ^ 2 = (y - b) ^ 2 := by
  have h1 : x ∈ {x | ∀ s ∈ S, x < s} ∪ {x | ∀ s ∈ S, s < x} := compl_eq_parts ho ▸ hx
  rcases h1 with h1 | h1
  · rcases left_part hc hne with h2 | ⟨b, h2, h3⟩
    · rw [h2] at h1; exact h1.elim
    · rw [h2] at h1
      refine ⟨b, eventually_of_mem (Iio_mem_nhds h1) fun y hy ↦ ?_⟩
      rw [h3 y hy]; ring
  · rcases right_part hc hne with h2 | ⟨b, h2, h3⟩
    · rw [h2] at h1; exact h1.elim
    · rw [h2] at h1
      exact ⟨b, eventually_of_mem (Ioi_mem_nhds h1) fun y hy ↦ by rw [h3 y hy]⟩

theorem hasDerivAt_sub_sq (b x : ℝ) : HasDerivAt (fun y ↦ (y - b) ^ 2) (2 * (x - b)) x := by
  simpa using ((hasDerivAt_id' x).sub_const b).fun_pow 2

theorem differentiable_dI_sq (hc : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty) :
    Differentiable ℝ fun x ↦ dI S x ^ 2 := fun x ↦ by
  by_cases hx : x ∈ S
  · exact (hasDerivAt_dI_sq_of_mem hx).differentiableAt
  · obtain ⟨b, hb⟩ := exists_eq_sq_of_notMem hc ho hne hx
    exact ((hasDerivAt_sub_sq b x).congr_of_eventuallyEq hb).differentiableAt

/-- `|(d_I²)'| = 2 d_I`. -/
theorem abs_deriv_dI_sq (hc : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty) (x : ℝ) :
    |deriv (fun y ↦ dI S y ^ 2) x| = 2 * dI S x := by
  by_cases hx : x ∈ S
  · rw [(hasDerivAt_dI_sq_of_mem hx).deriv, dI_eq_zero hx]; simp
  · obtain ⟨b, hb⟩ := exists_eq_sq_of_notMem hc ho hne hx
    have h1 : |x - b| = dI S x := by
      have h0 : 0 ≤ dI S x := infDist_nonneg
      rw [← abs_of_nonneg h0]
      exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 hb.self_of_nhds).symm
    rw [((hasDerivAt_sub_sq b x).congr_of_eventuallyEq hb).deriv, abs_mul, h1, abs_two]

/-- Off `I` the second derivative of `d_I²` is `2`. -/
theorem hasDerivAt_deriv_dI_sq_of_notMem (hc : IsClosed S) (ho : S.OrdConnected)
    (hne : S.Nonempty) (hx : x ∉ S) : HasDerivAt (deriv fun y ↦ dI S y ^ 2) 2 x := by
  obtain ⟨b, hb⟩ := exists_eq_sq_of_notMem hc ho hne hx
  have h1 : (deriv fun y ↦ dI S y ^ 2) =ᶠ[𝓝 x] fun y ↦ 2 * (y - b) := by
    filter_upwards [hb.eventually_nhds] with y hy
    exact ((hasDerivAt_sub_sq b y).congr_of_eventuallyEq hy).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  simpa using ((hasDerivAt_id' x).sub_const b).const_mul 2

/-- (1043): `d_I²` is `C¹`. -/
theorem contDiff_dI_sq (hc : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty) :
    ContDiff ℝ 1 fun x ↦ dI S x ^ 2 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_dI_sq hc ho hne, continuous_iff_continuousAt.2 fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · have h1 : deriv (fun y ↦ dI S y ^ 2) x = 0 := (hasDerivAt_dI_sq_of_mem hx).deriv
    rw [ContinuousAt, h1]
    refine squeeze_zero_norm (a := fun y ↦ 2 * dI S y) (fun y ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_deriv_dI_sq hc ho hne]
    · have h2 := ((continuous_dI S).tendsto x).const_mul 2
      rwa [dI_eq_zero hx, mul_zero] at h2
  · exact (hasDerivAt_deriv_dI_sq_of_notMem hc ho hne hx).continuousAt

/-- The second derivative of `d_I²` off the boundary of `I`. -/
theorem hasDerivAt_deriv_dI_sq (hc : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty)
    (hx : x ∉ frontier S) :
    HasDerivAt (deriv fun y ↦ dI S y ^ 2) (Sᶜ.indicator (fun _ ↦ 2) x) x := by
  by_cases hxS : x ∈ S
  · have h1 : x ∈ interior S := by
      by_contra hcon; exact hx ⟨subset_closure hxS, hcon⟩
    rw [indicator_of_notMem (s := Sᶜ) fun h ↦ h hxS]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 h1] with y hy
    exact (hasDerivAt_dI_sq_of_mem hy).deriv
  · rw [indicator_of_mem (s := Sᶜ) hxS]
    exact hasDerivAt_deriv_dI_sq_of_notMem hc ho hne hxS

/-- (1043-1044): `d_I²` is `C¹`, with second derivative `2 · 1_{ℝ \ I}` almost everywhere. -/
theorem dI_sq_second_derivative (hS : IsStripInterval S) :
    ContDiff ℝ 1 (fun x ↦ dI S x ^ 2) ∧
      ∀ᵐ x : ℝ, HasDerivAt (deriv fun y ↦ dI S y ^ 2) (Sᶜ.indicator (fun _ ↦ 2) x) x := by
  have hne : S.Nonempty := hS.interior.mono interior_subset
  refine ⟨contDiff_dI_sq hS.closed hS.ordConnected hne, ?_⟩
  have h1 : volume (frontier S) = 0 := hS.ordConnected.convex.addHaar_frontier volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
  exact hasDerivAt_deriv_dI_sq hS.closed hS.ordConnected hne hx

end AKMW.Growth

end
