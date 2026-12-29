module

public import AKMW.Defs.AsymptoticallyTangent
public import AKMW.Lib.Geometry.Bisectrix

/-!
# The convention of AKMW for hard confinement (702-704)
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r : ℝ}

/-- (702-704) If the angles `θ_n` place the tip on the positive imaginary axis,
`e^{iθ_n} i = (p - a_n)/|p - a_n|`, then `e^{iθ_n} → -τ`: the axes differ from the frame `τ` by a
rotation by `π + o(1)`. In particular they are asymptotically tangent. -/
theorem rotation_tendsto (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n)) {θ : ℕ → ℝ}
    (hθ : ∀ᶠ n in atTop, exp (θ n * I) * I = (p - a n) / dist p (a n)) :
    Tendsto (fun n ↦ exp (θ n * I)) atTop (𝓝 (-τ)) ∧ AsymptoticallyTangent θ τ := by
  have h1 : Tendsto (fun n ↦ exp (θ n * I)) atTop (𝓝 (-τ)) := by
    have h2 := (tip_direction hD hB hr hδ hδ0 ha).const_mul (-I)
    rw [show -I * -(I * τ) = -τ by linear_combination τ * I_sq] at h2
    refine h2.congr' ?_
    filter_upwards [hθ] with n h3
    rw [← h3]; linear_combination (-exp (θ n * I)) * I_sq
  refine ⟨h1, ?_⟩
  have h2 := h1.pow 2
  rw [neg_sq] at h2
  refine h2.congr fun n ↦ ?_
  rw [← exp_nat_mul]; norm_num

end AKMW.Geometry

end
