module

public import AKMW.Lib.Limit.Interior

/-!
# The interior `W^{2,q}` estimate, one pair of weak derivatives for all `q` (1028-1034)
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace
open scoped ENNReal NNReal

public section

namespace AKMW.Limit

variable {R : ℝ} {Ψ f : ℂ → ℝ}

/-- `L¹` is bounded by `L^q` on a disc. -/
theorem exists_L1_le (r : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) : ∃ K : ℝ≥0, ∀ h : ℂ → ℝ,
    AEStronglyMeasurable h (volume.restrict (ball 0 r)) →
      eLpNorm h 1 (volume.restrict (ball 0 r)) ≤ K * eLpNorm h q (volume.restrict (ball 0 r)) := by
  have hv : volume (ball (0 : ℂ) r) ≠ ⊤ := measure_ball_lt_top.ne
  have he : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne q ⊤ with rfl | hq'
    · simp
    · have : (1 : ℝ) ≤ q.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hq' hq
      exact div_le_one_of_le₀ this (by linarith)
  have hK : volume (ball (0 : ℂ) r) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg he hv
  refine ⟨(volume (ball (0 : ℂ) r) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)).toNNReal,
    fun h hh ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK, mul_comm]
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hh
  rwa [Measure.restrict_apply_univ] at this

/-- The estimate at one exponent. -/
theorem exists_interior_bound_at (hR : 0 < R) {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ Ψ f : ℂ → ℝ, Problem R Ψ f → ∃ (G : ℂ → ℂ →L[ℝ] ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
      TauCeti.HasWeakFDerivOn volume (disc R) Ψ G ∧ TauCeti.HasWeakFDerivOn volume (disc R) G H ∧
      eLpNorm Ψ q (volume.restrict (ball 0 R)) + eLpNorm G q (volume.restrict (ball 0 R)) +
          eLpNorm H q (volume.restrict (ball 0 R)) ≤
        C * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
          eLpNorm f q (volume.restrict (ball 0 (2 * R)))) := by
  obtain ⟨C₀, h0⟩ := exists_newton_bound (r := 2 * R) (by linarith) hq hq'
  obtain ⟨C₁, h1⟩ := exists_harmonic_bound hR
  obtain ⟨K, hK⟩ := exists_L1_le (2 * R) hq.le
  have hvt : volume (ball (0 : ℂ) R) ^ q.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ≥0∞) = volume (ball (0 : ℂ) R) ^ q.toReal⁻¹ :=
    ⟨_, ENNReal.coe_toNNReal hvt⟩
  have hsub : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have hμ : volume.restrict (ball (0 : ℂ) R) ≤ volume.restrict (ball 0 (2 * R)) :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨1 + 2 * (A * C₁ * K * (1 + C₀)) + 2 * C₀, fun Ψ f P ↦ ?_⟩
  set g := (ball (0 : ℂ) (2 * R)).indicator f with hg
  have hS : Source (2 * R) g := P.source
  obtain ⟨W, hW, b1, b2, b3⟩ := h0 g hS
  set T : ℂ → ℂ →L[ℝ] ℝ := fun x ↦ gradMap (TauCeti.cauchyTransform (fun z ↦ (g z : ℂ)) x) with hT
  have hgf : eLpNorm g q (volume.restrict (ball 0 (2 * R))) =
      eLpNorm f q (volume.restrict (ball 0 (2 * R))) :=
    eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [hg, indicator_of_mem hz])
  rw [hgf] at b1 b2 b3
  have hu : TauCeti.HasWeakFDerivOn volume (disc (2 * R)) (newton g) T := hS.hasWeakFDerivOn _
  have mu : AEStronglyMeasurable (newton g) (volume.restrict (ball 0 (2 * R))) :=
    hu.locallyIntegrableOn.aestronglyMeasurable
  have mT : AEStronglyMeasurable T (volume.restrict (ball 0 (2 * R))) :=
    hu.locallyIntegrableOn_deriv.aestronglyMeasurable
  have mW : AEStronglyMeasurable W (volume.restrict (ball 0 (2 * R))) :=
    (hW (disc (2 * R))).locallyIntegrableOn_deriv.aestronglyMeasurable
  have mΨ : AEStronglyMeasurable Ψ (volume.restrict (ball 0 (2 * R))) := P.int.aestronglyMeasurable
  -- the potential is integrable on the large disc
  have hf1 : eLpNorm f q (volume.restrict (ball 0 (2 * R))) ≠ ⊤ := by
    rw [← hgf]
    exact ((eLpNorm_restrict_le _ _ _ _).trans_lt (hS.memLp q).eLpNorm_lt_top).ne
  have hui : IntegrableOn (newton g) (ball 0 (2 * R)) := by
    refine ⟨mu, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm mu]
    exact (hK _ mu).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (b1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf1.lt_top)))
  obtain ⟨v, hv, hae, hb⟩ := h1 _ P.weaklyHarmonicOn (P.int.add hui)
  set X := eLpNorm Ψ q (volume.restrict (ball 0 (2 * R)))
  set Y := eLpNorm f q (volume.restrict (ball 0 (2 * R)))
  set J := ∫ z in ball 0 (2 * R), ‖Ψ z + newton g z‖ with hJ
  have hJe : ENNReal.ofReal J ≤ K * (1 + C₀) * (X + Y) := by
    have e : ENNReal.ofReal J = eLpNorm (fun z ↦ Ψ z + newton g z) 1
        (volume.restrict (ball 0 (2 * R))) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (P.int.add hui)).trans
        (eLpNorm_one_eq_lintegral_eNorm (mΨ.add mu)).symm
    rw [e]
    calc _ ≤ K * eLpNorm (fun z ↦ Ψ z + newton g z) q (volume.restrict (ball 0 (2 * R))) :=
          hK _ (mΨ.add mu)
      _ ≤ K * (X + C₀ * Y) := by
          gcongr
          exact (eLpNorm_add_le hq.le).trans (add_le_add le_rfl b1)
      _ ≤ K * (X + C₀ * Y + (Y + C₀ * X)) := mul_le_mul' le_rfl le_self_add
      _ = _ := by ring
  have hbd : ∀ {E : Type} [NormedAddCommGroup E] (F : ℂ → E),
      AEStronglyMeasurable F (volume.restrict (ball 0 R)) →
      (∀ x ∈ ball (0 : ℂ) R, ‖F x‖ ≤ C₁ * J) →
      eLpNorm F q (volume.restrict (ball 0 R)) ≤ A * C₁ * K * (1 + C₀) * (X + Y) := by
    intro E _ F hF hle
    have h2 := eLpNorm_le_of_ae_bound (p := q) hF
      (ae_restrict_of_forall_mem measurableSet_ball hle)
    rw [Measure.restrict_apply_univ, ← hA, ENNReal.ofReal_mul C₁.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] at h2
    calc _ ≤ (A : ℝ≥0∞) * (C₁ * (K * (1 + C₀) * (X + Y))) := h2.trans (by gcongr)
      _ = _ := by ring
  have hdv : HarmonicOnNhd (fderiv ℝ v) (ball 0 (2 * R)) := hv.fderiv
  have hddv : HarmonicOnNhd (fderiv ℝ (fderiv ℝ v)) (ball 0 (2 * R)) := hdv.fderiv
  have cdv := hdv.continuousOn.mono hsub
  have cddv := hddv.continuousOn.mono hsub
  have w1 : TauCeti.HasWeakFDerivOn volume (disc R) v (fderiv ℝ v) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (cdv.locallyIntegrableOn (disc R).isOpen.measurableSet)
      fun x hx ↦ (hv x (hsub hx)).1.differentiableAt (by norm_num)
  have w2 : TauCeti.HasWeakFDerivOn volume (disc R) (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (cddv.locallyIntegrableOn (disc R).isOpen.measurableSet)
      fun x hx ↦ (hdv x (hsub hx)).1.differentiableAt (by norm_num)
  refine ⟨fderiv ℝ v - T, fderiv ℝ (fderiv ℝ v) - W, ?_, w2.sub (hW _), ?_⟩
  · refine (w1.sub (hS.hasWeakFDerivOn (disc R))).congr_ae ?_
    filter_upwards [ae_mono hμ hae] with z hz
    simp only [Pi.sub_apply, ← hz, hg, add_sub_cancel_right]
  · have g1 : eLpNorm Ψ q (volume.restrict (ball 0 R)) ≤ X + Y :=
      (eLpNorm_mono_measure Ψ hμ).trans le_self_add
    have g2 : eLpNorm (fderiv ℝ v - T) q (volume.restrict (ball 0 R)) ≤
        A * C₁ * K * (1 + C₀) * (X + Y) + C₀ * (X + Y) := by
      have m := cdv.aestronglyMeasurable (μ := volume) measurableSet_ball
      refine (eLpNorm_sub_le hq.le).trans (add_le_add
        (hbd _ m fun x hx ↦ (hb x hx).2.1) (((eLpNorm_mono_measure T hμ).trans b2).trans ?_))
      gcongr; exact le_add_self
    have g3 : eLpNorm (fderiv ℝ (fderiv ℝ v) - W) q (volume.restrict (ball 0 R)) ≤
        A * C₁ * K * (1 + C₀) * (X + Y) + C₀ * (X + Y) := by
      have m := cddv.aestronglyMeasurable (μ := volume) measurableSet_ball
      refine (eLpNorm_sub_le hq.le).trans (add_le_add
        (hbd _ m fun x hx ↦ (hb x hx).2.2) (((eLpNorm_mono_measure W hμ).trans b3).trans ?_))
      gcongr; exact le_add_self
    calc _ ≤ (X + Y) + (A * C₁ * K * (1 + C₀) * (X + Y) + C₀ * (X + Y)) +
          (A * C₁ * K * (1 + C₀) * (X + Y) + C₀ * (X + Y)) := add_le_add (add_le_add g1 g2) g3
      _ = _ := by push_cast; ring

/-- The interior `W^{2,q}` estimate: `C q` depends only on `R` and `q`, and one pair of weak
derivatives serves all exponents, by uniqueness of weak derivatives. -/
theorem exists_interior_bound (hR : 0 < R) :
    ∃ C : ℝ≥0∞ → ℝ, (∀ q, 0 < C q) ∧ ∀ Ψ f : ℂ → ℝ, Problem R Ψ f →
      ∃ (G : ℂ → ℂ →L[ℝ] ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
        TauCeti.HasWeakFDerivOn volume (disc R) Ψ G ∧
        TauCeti.HasWeakFDerivOn volume (disc R) G H ∧ ∀ q : ℝ≥0∞, 1 < q → q < ⊤ →
          eLpNorm Ψ q (volume.restrict (ball 0 R)) + eLpNorm G q (volume.restrict (ball 0 R)) +
              eLpNorm H q (volume.restrict (ball 0 R)) ≤
            ENNReal.ofReal (C q) * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
              eLpNorm f q (volume.restrict (ball 0 (2 * R)))) := by
  classical
  have key : ∀ q : ℝ≥0∞, ∃ C : ℝ≥0, 1 < q → q < ⊤ → ∀ Ψ f : ℂ → ℝ, Problem R Ψ f →
      ∀ (G : ℂ → ℂ →L[ℝ] ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
        TauCeti.HasWeakFDerivOn volume (disc R) Ψ G →
        TauCeti.HasWeakFDerivOn volume (disc R) G H →
          eLpNorm Ψ q (volume.restrict (ball 0 R)) + eLpNorm G q (volume.restrict (ball 0 R)) +
              eLpNorm H q (volume.restrict (ball 0 R)) ≤
            C * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
              eLpNorm f q (volume.restrict (ball 0 (2 * R)))) := by
    intro q
    by_cases hq : 1 < q ∧ q < ⊤
    · obtain ⟨C, hC⟩ := exists_interior_bound_at hR hq.1 hq.2.ne
      refine ⟨C, fun _ _ Ψ f P G H hG hH ↦ ?_⟩
      obtain ⟨G', H', hG', hH', hle⟩ := hC Ψ f P
      have e1 : G =ᵐ[volume.restrict (ball 0 R)] G' := hG.ae_eq hG'
      have e2 : H =ᵐ[volume.restrict (ball 0 R)] H' := (hH.congr_ae e1).ae_eq hH'
      rwa [eLpNorm_congr_ae e1, eLpNorm_congr_ae e2]
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hq⟩
  choose C hC using key
  refine ⟨fun q ↦ C q + 1, fun q ↦ by positivity, fun Ψ f P ↦ ?_⟩
  obtain ⟨G, H, hG, hH, -⟩ := (exists_interior_bound_at hR (q := 2) (by norm_num)
    (by norm_num)).choose_spec Ψ f P
  refine ⟨G, H, hG, hH, fun q h1 h2 ↦ (hC q h1 h2 Ψ f P G H hG hH).trans ?_⟩
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end AKMW.Limit

end
