module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import AKMW.Defs.ArcSet
public import AKMW.Defs.Branch
public import AKMW.Defs.IsClosestAtDepth

/-!
# The frame at the singularity

`frame p τ` is the isometry `w ↦ p + τ w`. Distances, frontiers, branches and closest points are
transported to the coordinates `w = x + i y` of (243-250).
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}

/-- The isometry `w ↦ p + τ w` for `|τ| = 1`. -/
@[expose] noncomputable def frame (p τ : ℂ) (h : ‖τ‖ = 1) : ℂ ≃ᵢ ℂ where
  toFun w := p + τ * w
  invFun Z := conj τ * (Z - p)
  left_inv w := by
    have : conj τ * τ = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, h]; simp
    change conj τ * (p + τ * w - p) = w
    linear_combination w * this
  right_inv Z := by
    have : τ * conj τ = 1 := by rw [mul_conj, normSq_eq_norm_sq, h]; simp
    change p + τ * (conj τ * (Z - p)) = Z
    linear_combination (Z - p) * this
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    change dist (p + τ * z) (p + τ * w) = _
    rw [dist_eq_norm, dist_eq_norm, show p + τ * z - (p + τ * w) = τ * (z - w) by ring, norm_mul, h,
      one_mul]

theorem frame_apply (h : ‖τ‖ = 1) (w : ℂ) : frame p τ h w = p + τ * w := rfl

theorem dist_frame (h : ‖τ‖ = 1) (z w : ℂ) : dist (p + τ * z) (p + τ * w) = dist z w :=
  (frame p τ h).isometry.dist_eq z w

theorem dist_frame_tip (h : ‖τ‖ = 1) (w : ℂ) : dist (p + τ * w) p = ‖w‖ := by
  have := dist_frame (p := p) h w 0
  simpa using this

theorem exists_frame (h : ‖τ‖ = 1) (Z : ℂ) : ∃ w, Z = p + τ * w :=
  ⟨(frame p τ h).symm Z, ((frame p τ h).apply_symm_apply Z).symm⟩

theorem infDist_frame (h : ‖τ‖ = 1) (w : ℂ) (S : Set ℂ) :
    infDist (p + τ * w) S = infDist w ((fun w ↦ p + τ * w) ⁻¹' S) := by
  have h1 := infDist_image (x := w) (t := (fun w ↦ p + τ * w) ⁻¹' S) (frame p τ h).isometry
  have h2 : frame p τ h '' ((fun w ↦ p + τ * w) ⁻¹' S) = S :=
    image_preimage_eq S (frame p τ h).surjective
  rwa [h2] at h1

theorem frontier_frame (h : ‖τ‖ = 1) (D : Set ℂ) :
    (fun w ↦ p + τ * w) ⁻¹' frontier D = frontier ((fun w ↦ p + τ * w) ⁻¹' D) :=
  (frame p τ h).toHomeomorph.preimage_frontier D

theorem infDist_frontier_frame (h : ‖τ‖ = 1) (w : ℂ) (D : Set ℂ) :
    infDist (p + τ * w) (frontier D) = infDist w (frontier ((fun w ↦ p + τ * w) ⁻¹' D)) := by
  rw [infDist_frame h, frontier_frame h]

/-- The branch in coordinates. -/
theorem frame_mem_branch (h : ‖τ‖ = 1) (w : ℂ) : p + τ * w ∈ branch p τ fm fp y₀ ↔
    0 < w.im ∧ w.im < y₀ ∧ fm w.im ≤ w.re ∧ w.re ≤ fp w.im := by
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5⟩
    have : w = x + y * I := (frame p τ h).injective h5
    subst this
    simpa using ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨w.re, w.im, h1, h2, h3, h4, by rw [re_add_im]⟩

/-- The branch in the opposite direction, in the same coordinates. -/
theorem frame_mem_branch_neg (h : ‖τ‖ = 1) (w : ℂ) : p + τ * w ∈ branch p (-τ) fm fp y₀ ↔
    0 < -w.im ∧ -w.im < y₀ ∧ fm (-w.im) ≤ -w.re ∧ -w.re ≤ fp (-w.im) := by
  have := frame_mem_branch (p := p) (fm := fm) (fp := fp) (y₀ := y₀) ((norm_neg τ).trans h) (-w)
  simpa using this

/-- The arcs in coordinates. -/
theorem frame_preimage_arcSet (h : ‖τ‖ = 1) (f : ℝ → ℝ) (y₁ : ℝ) :
    (fun w ↦ p + τ * w) ⁻¹' arcSet p τ f y₁ = (fun y : ℝ ↦ (f y + y * I : ℂ)) '' Icc 0 y₁ := by
  ext w
  constructor
  · rintro ⟨y, hy, h1⟩
    exact ⟨y, hy, (frame p τ h).injective h1⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- The region of the chosen branch in coordinates. -/
@[expose] def region (fm fp : ℝ → ℝ) (y₀ : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ w.im < y₀ ∧ fm w.im ≤ w.re ∧ w.re ≤ fp w.im}

/-- `w` is a closest point to the tip at depth `δ`, in coordinates. -/
@[expose] def IsMin (E : Set ℂ) (fm fp : ℝ → ℝ) (y₀ r δ : ℝ) (w : ℂ) : Prop :=
  w ∈ region fm fp y₀ ∧ ‖w‖ ≤ r ∧ infDist w (frontier E) = δ ∧
    ∀ v ∈ region fm fp y₀, ‖v‖ ≤ r → infDist v (frontier E) = δ → ‖w‖ ≤ ‖v‖

/-- Closest points at a given depth in coordinates. -/
theorem isClosestAtDepth_frame (h : ‖τ‖ = 1) {r δ : ℝ} (w : ℂ) :
    IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * w) ↔
      IsMin ((fun w ↦ p + τ * w) ⁻¹' D) fm fp y₀ r δ w := by
  unfold IsClosestAtDepth IsMin
  simp only [mem_inter_iff, mem_closedBall, frame_mem_branch h, dist_frame_tip h,
    infDist_frontier_frame h, region, mem_ofPred_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro H v h1 h2 h3
    have := H (p + τ * v) (by rw [dist_frame_tip h]; exact ⟨(frame_mem_branch h v).2 h1, h2⟩)
      (by rw [infDist_frontier_frame h]; exact h3)
    rwa [dist_frame_tip h] at this
  · intro H b h1 h2
    obtain ⟨v, rfl⟩ := exists_frame (p := p) h b
    rw [dist_frame_tip h] at h1 ⊢
    rw [infDist_frontier_frame h] at h2
    exact H v ((frame_mem_branch h v).1 h1.1) h1.2 h2

end AKMW.Geometry

end
