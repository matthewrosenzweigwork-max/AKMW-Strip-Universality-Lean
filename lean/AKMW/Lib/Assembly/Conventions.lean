module

public import AKMW.Lib.Assembly.Universality
public import AKMW.Lib.Geometry.Arcs
public import AKMW.Lib.Geometry.Bisectrix
public import AKMW.Lib.Geometry.Rotation

/-!
# The universality theorem in the conventions of AKMW (paper 698-742)

For hard confinement AKMW place the tip on the positive imaginary axis; for free confinement their
imaginary axis is tangent to the bisectrix `{d₋ = d₊}`. Both conventions give axes that are
asymptotically tangent to the branch, so the limits of `akmw_universality` hold, also with the scale
`(N ΔQ(a_N))^{-1/2}`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

/-- The convention for hard confinement (702-704): for large `N` the rotation by `θ_N` puts the tip
`p` on the positive imaginary axis, seen from the center `a_N`. -/
@[expose] def TipOnAxis (p : ℂ) (a : ℕ → ℂ) (θ : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, exp (θ N * I) * I = (p - a N) / dist p (a N)

/-- The convention for free confinement (704-705): for large `N` the imaginary axis, whose direction
is `i e^{iθ_N}`, is tangent at `a_N` to the bisectrix `{d₋ = d₊}`, that is, it is in the kernel of
the derivative of `d₋ - d₊` (`a_N` is on the bisectrix by `Geometry.depth`). Here `d₋` and `d₊` are
the distances to the two arcs up to the height `y₁`. Under the hypotheses of
`Geometry.bisectrix_comparison`, `d₋ - d₊` is `C¹` at `a_N` with nonzero derivative for large `N`,
so this kernel is a line. The convention does not determine its orientation: see
`AxisTangent.add_pi`. -/
@[expose] def AxisTangent (p τ : ℂ) (fm fp : ℝ → ℝ) (y₁ : ℝ) (a : ℕ → ℂ) (θ : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) - infDist z (arcSet p τ fp y₁))
    (a N) (exp (θ N * I) * I) = 0

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ y₁ T r : ℝ}
  {a : ℕ → ℂ} {θ : ℕ → ℝ}

/-- Every unit vector is `i e^{iθ}` for some `θ`. -/
theorem exists_angle {v : ℂ} (hv : ‖v‖ = 1) : ∃ θ : ℝ, exp (θ * I) * I = v := by
  refine ⟨arg (v * -I), ?_⟩
  have h1 := norm_mul_exp_arg_mul_I (v * -I)
  rw [norm_mul, hv, norm_neg, norm_I, one_mul, ofReal_one, one_mul] at h1
  rw [h1]; linear_combination -v * I_sq

/-- Angles for the convention of the hard case exist. -/
theorem exists_tipOnAxis (h : ∀ᶠ N in atTop, a N ≠ p) : ∃ θ, TipOnAxis p a θ := by
  have h1 (N : ℕ) : ∃ θ : ℝ, a N ≠ p → exp (θ * I) * I = (p - a N) / dist p (a N) := by
    by_cases hN : a N = p
    · exact ⟨0, fun h ↦ absurd hN h⟩
    · have h2 : ‖p - a N‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hN))
      obtain ⟨θ, hθ⟩ := exists_angle (v := (p - a N) / dist p (a N)) (by
        rw [norm_div, Complex.norm_real, dist_eq_norm, norm_norm, div_self h2])
      exact ⟨θ, fun _ ↦ hθ⟩
  choose θ hθ using h1
  exact ⟨θ, h.mono hθ⟩

/-- A real linear functional on `ℂ` vanishes on some `i e^{iθ}`. -/
theorem exists_angle_kernel (L : ℂ →L[ℝ] ℝ) : ∃ θ : ℝ, L (exp (θ * I) * I) = 0 := by
  by_cases h : L 1 = 0
  · obtain ⟨θ, hθ⟩ := exists_angle (v := 1) norm_one
    exact ⟨θ, by rw [hθ, h]⟩
  · set v : ℂ := L I • (1 : ℂ) - L 1 • I with hv
    have h0 : L v = 0 := by
      rw [hv, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hv0 : v ≠ 0 := fun h1 ↦ h (by simpa [hv] using congrArg im h1)
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    obtain ⟨θ, hθ⟩ := exists_angle (v := ‖v‖⁻¹ • v) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    exact ⟨θ, by rw [hθ, map_smul, h0, smul_zero]⟩

/-- Angles for the convention of the free case exist. -/
theorem exists_axisTangent (p τ : ℂ) (fm fp : ℝ → ℝ) (y₁ : ℝ) (a : ℕ → ℂ) :
    ∃ θ, AxisTangent p τ fm fp y₁ a θ := by
  choose θ hθ using fun N ↦ exists_angle_kernel (fderiv ℝ (fun z ↦
    infDist z (arcSet p τ fm y₁) - infDist z (arcSet p τ fp y₁)) (a N))
  exact ⟨θ, .of_forall hθ⟩

/-- The convention of the free case leaves the orientation of the axis open, for each `N`. -/
theorem AxisTangent.add_pi (h : AxisTangent p τ fm fp y₁ a θ) {θ' : ℕ → ℝ}
    (hθ' : ∀ N, θ' N = θ N ∨ θ' N = θ N + Real.pi) : AxisTangent p τ fm fp y₁ a θ' := by
  filter_upwards [h] with N hN
  rcases hθ' N with h1 | h1
  · rw [h1]; exact hN
  · rw [h1, ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one, neg_mul, map_neg, hN, neg_zero]

/-- (704-719): if the imaginary axis is tangent to the bisectrix, it is asymptotically tangent to
the branch. The orientation is left open: `e^{iθ_N}` is close to `τ` or to `-τ`, possibly depending
on `N`. -/
theorem AxisTangent.asymptoticallyTangent {C c : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hy₁ : y₁ ∈ Ioo 0 y₀)
    (hreg : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y)
    (hT : 0 < T) (hr : 0 < r) (hc : 0 < c) (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N))
    (hθ : AxisTangent p τ fm fp y₁ a θ) : AsymptoticallyTangent θ τ := by
  -- the depth `T s_N` is replaced by `1` at `N = 0`, where `s_N = 0`
  set δ : ℕ → ℝ := fun N ↦ if N = 0 then 1 else T * scale c N with hδ
  have hδe : ∀ᶠ N in atTop, δ N = T * scale c N := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    simp only [hδ, ite_eq_right hN]
  have hδ1 (N : ℕ) : 0 < δ N := by
    by_cases hN : N = 0
    · simp only [hδ, ite_eq_left hN]; exact one_pos
    · simp only [hδ, ite_eq_right hN]
      exact mul_pos hT (Limit.scale_pos hc (Nat.pos_of_ne_zero hN))
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 := (Limit.tendsto_scale hc).const_mul T
    rw [mul_zero] at h1
    exact h1.congr' (hδe.mono fun _ h ↦ h.symm)
  obtain ⟨-, -, -, -, h⟩ := Geometry.bisectrix_comparison hD hB hy₁ hreg hr hδ1 hδ0
    (by filter_upwards [ha, hδe] with N h1 h2; rwa [h2])
  have h1 := (h (fun N ↦ exp (θ N * I) * I)
    (fun N ↦ by rw [norm_mul, norm_I, mul_one, norm_exp_ofReal_mul_I]) hθ).neg
  rw [neg_neg] at h1
  refine h1.congr fun N ↦ ?_
  rw [mul_pow, I_sq, ← exp_natCast_mul]; norm_num

/-- The conclusions for one branch, in the conventions of AKMW. -/
theorem branch_conventions (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hr : 0 < r)
    (h : IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
      IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) :
    ∃ y₂ ∈ Ioo 0 y₀, ∀ y₁ ∈ Ioc 0 y₂, ∀ T > 0,
      (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
        (T * scale (fieldLap Q p) N) a) ∧
      ∀ a : ℕ → ℂ, (∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
        (T * scale (fieldLap Q p) N) (a N)) →
      ((∃ θ, TipOnAxis p a θ) ∧ ∀ θ, TipOnAxis p a θ →
        Tendsto (fun N ↦ exp (θ N * I)) atTop (𝓝 (-τ)) ∧
        LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
          (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} ∧
        LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
          (fun N ↦ scale (fieldLap Q (a N)) N) θ (Khard T) {z | |z.re| ≠ T}) ∧
      ((∃ θ, AxisTangent p τ fm fp y₁ a θ) ∧ ∀ θ, AxisTangent p τ fm fp y₁ a θ →
        AsymptoticallyTangent θ τ ∧ (FreeSetting Q σ D →
          LocalLimit id (fun N ↦ expWeight Q N) a
            (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ ∧
          LocalLimit id (fun N ↦ expWeight Q N) a
            (fun N ↦ scale (fieldLap Q (a N)) N) θ (Kfree T) univ)) := by
  have hD := isClosed_droplet hset
  have hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀ :=
    h.imp And.right And.right
  obtain ⟨y₂, hy₂, C, hreg⟩ := Geometry.singularity_arcs_regular hD h
  refine ⟨y₂, hy₂, fun y₁ hy₁ T hT ↦ ⟨exists_centers hD hB hT hr hc, fun a ha ↦
    ⟨⟨?_, fun θ hθ ↦ ?_⟩,
    exists_axisTangent _ _ _ _ _ _, fun θ hθ ↦ ?_⟩⟩⟩
  · refine exists_tipOnAxis (ha.mono fun N h1 h2 ↦ ?_)
    have h3 := branch_subset_side (hB.elim And.left And.left) h1.1.1
    rw [h2] at h3
    exact notMem_side h3
  · obtain ⟨h1, h2⟩ := Geometry.rotation_tendsto hD hB hr
      ((eventually_scale_pos hc).mono fun N h ↦ mul_pos hT h)
      (by simpa using (Limit.tendsto_scale hc).const_mul T) ha hθ
    refine ⟨h1, singular_hard hset hp hc hB hT hr ha h2, ?_⟩
    simpa using singular_rescaled (hard := True) (hset.imp id fun h ↦ ⟨h, trivial⟩) hp hc hB hT hr
      ha h2
  · have h1 := AxisTangent.asymptoticallyTangent hD hB ⟨hy₁.1, hy₁.2.trans_lt hy₂.2⟩
      (fun f hf ↦ ⟨(hreg f hf).1.mono (Ioo_subset_Ioo_right hy₁.2),
        fun y hy ↦ (hreg f hf).2 y ⟨hy.1, hy.2.trans_le hy₁.2⟩⟩) hT hr hc ha hθ
    refine ⟨h1, fun hf ↦ ⟨singular_free hf hp hc hB hT hr ha h1, ?_⟩⟩
    simpa using singular_rescaled (hard := False) (Or.inl hf) hp hc hB hT hr ha h1

/-- The universality theorem (218-240) in the conventions of AKMW (698-742), for cusps and double
points. Every local branch `B` is bounded by two arcs, given by the structure theorems; for a double
point each of the two branches has its own arcs and its own direction `τ` from the tip into the
branch.

* Hard confinement: if the tip is on the positive imaginary axis, then `e^{iθ_N} → -τ`.
* Free confinement: if the imaginary axis is tangent to the bisectrix `{d₋ = d₊}`, then
  `e^{2iθ_N} → τ²`. The convention does not fix the orientation of the axis, so `e^{iθ_N}` is close
  to `τ` or to `-τ`, possibly depending on `N`; the limit is the same.

In both cases such angles exist, and the limits hold with the scale `(N ΔQ(p))^{-1/2}` and with the
scale `(N ΔQ(a_N))^{-1/2}` of AKMW. The height `y₁` up to which the arcs are used is any small
one. -/
theorem akmw_universality_conventions (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hsing : IsConformalCusp D p ∨ IsDoublePoint D p ∧ (FreeSetting Q σ D ∨ p ∈ σ.support)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, (∃ B, IsLocalBranch D p r B) ∧
      ∀ B, IsLocalBranch D p r B → ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ),
        (IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
          IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) ∧
        B = branch p τ fm fp y₀ ∩ closedBall p r ∧
        ∃ y₂ ∈ Ioo 0 y₀, ∀ y₁ ∈ Ioc 0 y₂, ∀ T > 0,
          (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) a) ∧
          ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
              IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) (a N)) →
            ((∃ θ, TipOnAxis p a θ) ∧ ∀ θ, TipOnAxis p a θ →
              Tendsto (fun N ↦ exp (θ N * I)) atTop (𝓝 (-τ)) ∧
              LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
                (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} ∧
              LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
                (fun N ↦ scale (fieldLap Q (a N)) N) θ (Khard T) {z | |z.re| ≠ T}) ∧
            ((∃ θ, AxisTangent p τ fm fp y₁ a θ) ∧ ∀ θ, AxisTangent p τ fm fp y₁ a θ →
              AsymptoticallyTangent θ τ ∧ (FreeSetting Q σ D →
                LocalLimit id (fun N ↦ expWeight Q N) a
                  (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ ∧
                LocalLimit id (fun N ↦ expWeight Q N) a
                  (fun N ↦ scale (fieldLap Q (a N)) N) θ (Kfree T) univ)) := by
  have hD := isClosed_droplet hset
  rcases hsing with hcusp | ⟨hdp, hs⟩
  · obtain ⟨τ, fm, fp, y₀, hB⟩ := Geometry.cusp_hasOneBranch hD hcusp
    obtain ⟨r₀, hr₀, h⟩ := isLocalBranch_one hB
    refine ⟨r₀, hr₀, fun r hr ↦ ⟨⟨_, (h r hr _).2 rfl⟩, fun B hBr ↦ ?_⟩⟩
    obtain rfl := (h r hr B).1 hBr
    exact ⟨τ, fm, fp, y₀, Or.inl ⟨hcusp, hB⟩, rfl,
        branch_conventions hset hp hc hr.1 (Or.inl ⟨hcusp, hB⟩)⟩
  · have hs' : p ∈ σ.support := hs.elim (fun hf ↦ hf.droplet ▸ hD.frontier_subset hp) id
    obtain ⟨τ, fm, fp, gm, gp, y₀, y₁, hτ, ha, hb, r₁, hr₁, hE⟩ :=
      Geometry.doublePoint_hasTwoBranches hD hdp fun r hr ↦
        Geometry.area_pos_of_mem_support hset hp hs' hc hr
    have hB : HasTwoBranches D p τ fm fp y₀ := ⟨hτ, ha, gm, gp, y₁, hb, r₁, hr₁, hE⟩
    have hB' := hasTwoBranches_swap hτ ha hb hr₁ hE
    obtain ⟨r₀, hr₀, h⟩ := isLocalBranch_two hτ ha hb hr₁ hE
    refine ⟨r₀, hr₀, fun r hr ↦ ⟨⟨_, (h r hr _).2 (Or.inl rfl)⟩, fun B hBr ↦ ?_⟩⟩
    rcases (h r hr B).1 hBr with rfl | rfl
    · exact ⟨τ, fm, fp, y₀, Or.inr ⟨hdp, hB⟩, rfl,
        branch_conventions hset hp hc hr.1 (Or.inr ⟨hdp, hB⟩)⟩
    · exact ⟨-τ, gm, gp, y₁, Or.inr ⟨hdp, hB'⟩, rfl,
        branch_conventions hset hp hc hr.1 (Or.inr ⟨hdp, hB'⟩)⟩

end AKMW.Assembly

end
