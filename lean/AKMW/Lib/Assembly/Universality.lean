module

public import AKMW.Lib.Assembly.Branches
public import AKMW.Lib.Assembly.Singular
public import AKMW.Lib.Geometry.Cusp
public import AKMW.Lib.Geometry.DoubleMain
public import AKMW.Lib.Geometry.DepthMain
public import AKMW.Lib.Geometry.Mass

/-!
# The universality theorem at cusps and double points (paper 218-241, 652-696)

The assembly of `th:akmw` from the local limits of `Singular.lean` and the structure of the droplet
near the singularity.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ T r : ℝ}

/-- For every small depth there are centers on the branch. -/
theorem exists_centers (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T) (hr : 0 < r)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, ∃ a,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) a := by
  have h1 : Tendsto (fun N ↦ T * scale c N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (Limit.tendsto_scale hc).const_mul T,
      (eventually_scale_pos hc).mono fun N h ↦ mul_pos hT h⟩
  exact h1.eventually (Geometry.depth hD hB hr).1

/-- The other branch of a double point is a branch in the same sense, with the frame `-τ`. -/
theorem hasTwoBranches_swap {gm gp : ℝ → ℝ} {y₁ r₁ : ℝ} (hτ : ‖τ‖ = 1) (ha : IsArcPair fm fp y₀)
    (hb : IsArcPair gm gp y₁) (hr₁ : 0 < r₁) (hD : D ∩ ball p r₁ =
      ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r₁) :
    HasTwoBranches D p (-τ) gm gp y₁ :=
  ⟨by rwa [norm_neg], hb, fm, fp, y₀, ha, r₁, hr₁, by rw [neg_neg, hD, union_right_comm]⟩

/-- The conclusions of the universality theorem for one branch. -/
theorem branch_universality (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) (hT : 0 < T) :
    (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) a) ∧
    ∀ a : ℕ → ℂ, (∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
        (T * scale (fieldLap Q p) N) (a N)) →
      ∀ θ : ℕ → ℝ, AsymptoticallyTangent θ τ →
        (FreeSetting Q σ D → LocalLimit id (fun N ↦ expWeight Q N) a
          (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ) ∧
        LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
          (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} :=
  ⟨exists_centers (isClosed_droplet hset) hB hT hr hc, fun _ ha _ hθ ↦
    ⟨fun hf ↦ singular_free hf hp hc hB hT hr ha hθ,
      singular_hard hset hp hc hB hT hr ha hθ⟩⟩

/-- T1 (218-240): local universality at conformal cusps and double points, on every local branch. -/
theorem akmw_universality (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hsing : IsConformalCusp D p ∨ IsDoublePoint D p ∧ (FreeSetting Q σ D ∨ p ∈ σ.support)) :
    ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ),
      (IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
        IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, (∃ B, IsLocalBranch D p r B) ∧
      ∀ B, IsLocalBranch D p r B → ∀ T > 0,
        (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) a) ∧
        ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
            IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) (a N)) →
          ∀ θ : ℕ → ℝ, AsymptoticallyTangent θ τ →
            (FreeSetting Q σ D → LocalLimit id (fun N ↦ expWeight Q N) a
              (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ) ∧
            LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
              (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} := by
  have hD := isClosed_droplet hset
  rcases hsing with hcusp | ⟨hdp, hs⟩
  · obtain ⟨τ, fm, fp, y₀, hB⟩ := Geometry.cusp_hasOneBranch hD hcusp
    obtain ⟨r₀, hr₀, h⟩ := isLocalBranch_one hB
    refine ⟨τ, fm, fp, y₀, Or.inl ⟨hcusp, hB⟩, r₀, hr₀, fun r hr ↦
      ⟨⟨_, (h r hr _).2 rfl⟩, fun B hBr T hT ↦ ?_⟩⟩
    rw [(h r hr B).1 hBr]
    exact branch_universality hset hp hc (Or.inl hB) hr.1 hT
  · have hs' : p ∈ σ.support := hs.elim (fun hf ↦ hf.droplet ▸ hD.frontier_subset hp) id
    obtain ⟨τ, fm, fp, gm, gp, y₀, y₁, hτ, ha, hb, r₁, hr₁, hE⟩ :=
      Geometry.doublePoint_hasTwoBranches hD hdp fun r hr ↦
        Geometry.area_pos_of_mem_support hset hp hs' hc hr
    have hB : HasTwoBranches D p τ fm fp y₀ := ⟨hτ, ha, gm, gp, y₁, hb, r₁, hr₁, hE⟩
    have hB' := hasTwoBranches_swap hτ ha hb hr₁ hE
    obtain ⟨r₀, hr₀, h⟩ := isLocalBranch_two hτ ha hb hr₁ hE
    refine ⟨τ, fm, fp, y₀, Or.inr ⟨hdp, hB⟩, r₀, hr₀, fun r hr ↦
      ⟨⟨_, (h r hr _).2 (Or.inl rfl)⟩, fun B hBr T hT ↦ ?_⟩⟩
    rcases (h r hr B).1 hBr with rfl | rfl
    · exact branch_universality hset hp hc (Or.inr hB) hr.1 hT
    · obtain ⟨k1, k2⟩ := branch_universality hset hp hc (Or.inr hB') hr.1 hT
      exact ⟨k1, fun a ha' θ hθ ↦ k2 a ha' θ (by rwa [AsymptoticallyTangent, neg_sq])⟩

end AKMW.Assembly

end
