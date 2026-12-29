module

public import AKMW.Lib.Dbar.RadialMoll
public import AKMW.Lib.Dbar.WeakLimit

/-!
# The general case of `lem:horm` along the printed route (1414-1429)

The solutions `u_j` for the convolutions `Φ_j`, the displayed inequalities (1419-1425), and the
passage to the limit (1426-1429). The solutions for the smooth weights `Φ_j` are those of
`exists_riesz_solution`. These rest on `exists_dbarEq_of_moll`, as does `AKMW.hormander`, so
this is not an independent proof of it. Nothing here is used there.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ComplexConjugate ContDiff ENNReal

public section

namespace AKMW.Dbar

variable {Φ P ρ : ℂ → ℝ} {h u : ℂ → ℂ} {a : ℝ} {ε : ℕ → ℝ} {U : Set ℂ}

/-- `Φ_j`, the convolution of `Φ` with the density `ρ` at scale `ε_j`. -/
@[expose] noncomputable def radApprox (ρ Φ : ℂ → ℝ) (ε : ℕ → ℝ) (j : ℕ) : ℂ → ℝ :=
  fun z ↦ radMean ρ Φ z (ε j)

theorem lintegral_eq_normW_sq (hi : Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-P z)) area) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-P z)) ∂area = ENNReal.ofReal (normW P u ^ 2) := by
  rw [normW_sq, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z ↦ by
    simp only [Pi.zero_apply]; positivity)]
  refine lintegral_congr fun z ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem integrable_area_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    Integrable f area ↔ Integrable f volume := by
  rw [← integrableOn_univ, integrableOn_area_iff, integrableOn_univ]

theorem integrable_datum (hP : LocBdd P) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-P z)) area :=
  integrable_area_iff.2 (integrable_normSq_mul_exp hP.neg hh.continuous hhc)

/-- A larger weight function gives a smaller integral. -/
theorem lintegral_weight_mono {P₁ P₂ : ℂ → ℝ} (hP : ∀ z, P₁ z ≤ P₂ z) (u : ℂ → ℂ) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-P₂ z)) ∂area ≤
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-P₁ z)) ∂area :=
  lintegral_mono fun z ↦ mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hP z))))

/-- The solution for a smooth weight, with the bound in the form (1391). -/
theorem exists_riesz_solution' (hP : ContDiff ℝ ∞ P)
    (h0 : ∀ z, 0 ≤ (Laplacian.laplacian P : ℂ → ℝ) z) (ha0 : 0 < a) (hU : IsOpen U)
    (ha : ∀ z ∈ U, a ≤ (Laplacian.laplacian P : ℂ → ℝ) z) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hsub : tsupport h ⊆ U) :
    ∃ u, (∀ v, ContDiff ℝ ∞ v → HasCompactSupport v → ipW P u (adj P v) = ipW P h v) ∧
      DbarEq u h ∧ ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-P z)) ∂area ≤
        ENNReal.ofReal (4 / a) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-P z)) ∂area := by
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_riesz_solution hP h0 ha0 hU ha hh hhc hsub
  refine ⟨u, h1, h4, ?_⟩
  rw [lintegral_eq_normW_sq h2,
    lintegral_eq_normW_sq (integrable_datum (.of_continuous hP.continuous) hh hhc),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (normW_nonneg _ _) h3 2).trans_eq ?_)
  have h5 : (a ^ (-(1 / 2) : ℝ)) ^ 2 = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_neg_one]; norm_num
  rw [mul_pow, mul_pow, h5]; ring

/-- The general case along the printed route. For the convolutions `Φ_j` of `Φ` with any smooth
nonnegative radial density at scales `ε_j ↓ 0`, there are solutions `u_j` for `Φ_j` (`j ≥ j₀`), the
displayed inequalities (1419-1425) hold for `j ≥ max k j₀`, one subsequence converges weakly in every
`L²(e^{-Φ_k} dA)` to the same `v`, and `v` solves the equation with the bound (1391) (1426-1429). -/
theorem exists_solutions_weak_limit (hs : IsSubharmonic Φ) (ha : 0 < a) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hU : IsOpen U) (hsub : tsupport h ⊆ U)
    (hlap : LaplacianGE Φ (fun _ ↦ a) U) (H : IsDensity ρ) (hε : ∀ j, 0 < ε j) (hanti : Antitone ε)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ (u : ℕ → ℂ → ℂ) (j₀ : ℕ),
      (∀ j ≥ j₀, DbarEq (u j) h ∧ ∀ v, ContDiff ℝ ∞ v → HasCompactSupport v →
        ipW (radApprox ρ Φ ε j) (u j) (adj (radApprox ρ Φ ε j) v) =
          ipW (radApprox ρ Φ ε j) h v) ∧
      (∀ k, ∀ j ≥ max k j₀,
        ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-radApprox ρ Φ ε k z)) ∂area ≤
          ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-radApprox ρ Φ ε j z)) ∂area ∧
        ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-radApprox ρ Φ ε j z)) ∂area ≤
          ENNReal.ofReal (4 / a) *
            ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ v : ℂ → ℂ,
        (∀ k, ∀ g : ℂ → ℂ, AEStronglyMeasurable g area →
          ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-radApprox ρ Φ ε k z)) ∂area < ⊤ →
            Tendsto (fun i ↦ ipW (radApprox ρ Φ ε k) (u (m i)) g) atTop
              (𝓝 (ipW (radApprox ρ Φ ε k) v g))) ∧
        DbarEq v h ∧
        ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
          ENNReal.ofReal (4 / a) *
            ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area := by
  obtain ⟨hsm, h0, hmono, hge, hto, V, hV, hKV, -, hev⟩ :=
    radial_approximation hs H hε hanti hlim hhc.isCompact hU hsub hlap
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  set Ψ : ℕ → ℂ → ℝ := radApprox ρ Φ ε with hΨ
  have hΨb : ∀ k, LocBdd (Ψ k) := fun k ↦ .of_continuous (hsm k).continuous
  set B : ℝ≥0∞ := ENNReal.ofReal (4 / a) *
    ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area with hB
  have hBt : B ≠ ⊤ := by
    rw [hB, lintegral_eq_normW_sq (integrable_datum hs.locBdd hh hhc)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- the solutions for `Φ_j`
  have hex : ∀ j, ∃ u : ℂ → ℂ, AEStronglyMeasurable u volume ∧ (j₀ ≤ j → DbarEq u h ∧
      (∀ v, ContDiff ℝ ∞ v → HasCompactSupport v → ipW (Ψ j) u (adj (Ψ j) v) = ipW (Ψ j) h v) ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ j z)) ∂area ≤ B) := fun j ↦ by
    by_cases hj : j₀ ≤ j
    · obtain ⟨u, h1, h2, h3⟩ := exists_riesz_solution' (hsm j) (h0 j) ha hV (hj₀ j hj) hh hhc hKV
      exact ⟨u, (locallyIntegrable_area_iff.1 h2.1).aestronglyMeasurable, fun _ ↦ ⟨h2, h1,
        h3.trans (mul_le_mul' le_rfl (lintegral_weight_mono (hge j) h))⟩⟩
    · exact ⟨0, aestronglyMeasurable_zero, fun h ↦ absurd h hj⟩
  choose u hum hu using hex
  have hineq : ∀ k, ∀ j ≥ max k j₀,
      ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ k z)) ∂area ≤
        ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ j z)) ∂area ∧
      ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ j z)) ∂area ≤ B := fun k j hj ↦
    ⟨lintegral_weight_mono (fun z ↦ hmono z ((le_max_left _ _).trans hj)) _,
      (hu j ((le_max_right _ _).trans hj)).2.2⟩
  -- the weak limit
  have hp0 : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hiff : ∀ X, ENNReal.ofReal Real.pi⁻¹ * X ≤ B ↔ X ≤ (ENNReal.ofReal Real.pi⁻¹)⁻¹ * B :=
    fun X ↦ ENNReal.mul_le_iff_le_inv hp0 ENNReal.ofReal_ne_top
  obtain ⟨m, hm, v, hvm, hvl, hvb, hvlim⟩ := exists_weak_limit hΨb hum
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hp0) hBt) (J := fun k ↦ max k j₀) fun k j hj ↦ by
      rw [← hiff, ← lintegral_area']
      exact (hineq k j hj).1.trans (hineq k j hj).2
  refine ⟨u, j₀, fun j hj ↦ ⟨(hu j hj).1, (hu j hj).2.1⟩, hineq, m, hm, v, fun k g hg hgf ↦ ?_, ?_, ?_⟩
  · have hgv : AEStronglyMeasurable g volume :=
      hg.mono_ac (Measure.absolutelyContinuous_smul hp0)
    rw [lintegral_area'] at hgf
    have hgf' : ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ k z)) ≠ ⊤ := fun hcon ↦ by
      rw [hcon, ENNReal.mul_top hp0] at hgf
      exact lt_irrefl _ hgf
    have h1 := hvlim k g (memLp_two_of_lintegral_le
      ((measurable_hw (hΨb k).neg).aestronglyMeasurable.mul hgv) hgf' (by
        simp only [enorm_hw_mul_sq]; exact le_rfl))
    simp only [ipW, integral_area_complex]
    exact h1.const_mul _
  · exact dbarEq_of_weak_limit (hΨb 0) hvl (hvlim 0) ((hm.tendsto_atTop.eventually_ge_atTop j₀).mono
      fun i hi ↦ (hu _ hi).1)
  · refine lintegral_le_of_antitone (fun k ↦ (hΨb k).meas) hmono hto hvm fun k ↦ ?_
    rw [lintegral_area', hiff]
    exact hvb k

/-- `lem:horm`: the passage from smooth weights to `Φ` along the printed route, with an existing
density and the scales `1 / (j + 1)`. The solutions for `Φ_j` are those of
`exists_riesz_solution`. -/
theorem hormander_printed (hs : IsSubharmonic Φ) (ha : 0 < a) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hU : IsOpen U) (hsub : tsupport h ⊆ U)
    (hlap : LaplacianGE Φ (fun _ ↦ a) U) :
    ∃ v : ℂ → ℂ, DbarEq v h ∧
      ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / a) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area := by
  obtain ⟨ρ, H, -⟩ := exists_isDensity
  obtain ⟨-, -, -, -, -, -, v, -, h1, h2⟩ := exists_solutions_weak_limit hs ha hh hhc hU hsub hlap H
    (ε := fun j ↦ 1 / ((j : ℝ) + 1)) (fun j ↦ by positivity)
    (fun i j hij ↦ one_div_le_one_div_of_le (by positivity)
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith)) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨v, h1, h2⟩

end AKMW.Dbar

end
