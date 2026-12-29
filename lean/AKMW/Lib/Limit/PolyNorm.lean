module

public import AKMW.Lib.Limit.Quadratic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The sup norm and the `L¹` norm of polynomials on a disc (1016-1025)

`‖P‖_{L^∞(B)} ≤ C_B ‖P‖_{L¹(B)}` for real or complex polynomials in `x`, `y` of bounded degree,
and the display (1019-1023), in which the integral over `B` is split at an arbitrary set `E`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The value at `z = x + i y` of a polynomial in the real variables `x`, `y`. -/
@[expose] noncomputable def polyVal (P : MvPolynomial (Fin 2) 𝕜) (z : ℂ) : 𝕜 :=
  MvPolynomial.eval ![(z.re : 𝕜), (z.im : 𝕜)] P

theorem continuous_polyVal (P : MvPolynomial (Fin 2) 𝕜) : Continuous (polyVal P) := by
  unfold polyVal
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact RCLike.continuous_ofReal.comp continuous_re
  · exact RCLike.continuous_ofReal.comp continuous_im

theorem eq_zero_of_polyVal {P : MvPolynomial (Fin 2) 𝕜} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z ∈ ball z₀ ρ, polyVal P z = 0) : P = 0 := by
  have hinf : ∀ x : ℝ, ((RCLike.ofReal : ℝ → 𝕜) '' Ioo (x - ρ / 2) (x + ρ / 2)).Infinite :=
    fun x ↦ (Ioo_infinite (by linarith)).image RCLike.ofReal_injective.injOn
  refine MvPolynomial.funext_set
    ![(RCLike.ofReal : ℝ → 𝕜) '' Ioo (z₀.re - ρ / 2) (z₀.re + ρ / 2),
      (RCLike.ofReal : ℝ → 𝕜) '' Ioo (z₀.im - ρ / 2) (z₀.im + ρ / 2)] (fun i ↦ ?_) fun x hx ↦ ?_
  · fin_cases i
    · exact hinf _
    · exact hinf _
  · obtain ⟨u, hu, hu'⟩ := hx 0 (mem_univ _)
    obtain ⟨v, hv, hv'⟩ := hx 1 (mem_univ _)
    have hz : (⟨u, v⟩ : ℂ) ∈ ball z₀ ρ := by
      rw [mem_ball, dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |u - z₀.re| < ρ / 2 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 : |v - z₀.im| < ρ / 2 := abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simp only [sub_re, sub_im]
      linarith
    have h3 := h _ hz
    have hxe : x = ![((⟨u, v⟩ : ℂ).re : 𝕜), ((⟨u, v⟩ : ℂ).im : 𝕜)] := by
      funext i
      fin_cases i
      · exact hu'.symm
      · exact hv'.symm
    rw [map_zero, ← h3, polyVal, hxe]

/-- Two linear maps on a finite dimensional space, one of them injective. -/
theorem exists_norm_le_of_injective {V E F : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (S : V →ₗ[𝕜] F) (T : V →ₗ[𝕜] E) (hT : Function.Injective T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖S v‖ ≤ C * ‖T v‖ := by
  let e := LinearEquiv.ofInjective T hT
  let L := (S ∘ₗ e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖, norm_nonneg _, fun v ↦ ?_⟩
  have h := L.le_opNorm (e v)
  have h1 : L (e v) = S v := by simp [L]
  rwa [h1] at h

theorem memLp_polyVal (P : MvPolynomial (Fin 2) 𝕜) (z₀ : ℂ) (ρ : ℝ) :
    MemLp (polyVal P) 1 (area.restrict (ball z₀ ρ)) :=
  memLp_one_iff_integrable.2 (((continuous_polyVal P).continuousOn.integrableOn_compact
    (isCompact_closedBall z₀ ρ)).mono_set ball_subset_closedBall)

/-- (1016-1017): `‖P‖_{L^∞(B)} ≤ C_B ‖P‖_{L¹(B)}` for polynomials of degree at most `d` in `x`,
`y`; the paper has `d = 2`. -/
theorem exists_eLpNorm_top_le (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MvPolynomial (Fin 2) 𝕜, P.totalDegree ≤ d →
      eLpNorm (polyVal P) ⊤ (area.restrict (ball z₀ ρ)) ≤
        ENNReal.ofReal C * eLpNorm (polyVal P) 1 (area.restrict (ball z₀ ρ)) := by
  set μ := area.restrict (ball z₀ ρ) with hμ
  have hcs : CompactSpace (closedBall z₀ ρ) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let V := MvPolynomial.restrictTotalDegree (Fin 2) 𝕜 d
  let T : V →ₗ[𝕜] Lp 𝕜 1 μ :=
    { toFun := fun P ↦ (memLp_polyVal P.1 z₀ ρ).toLp
      map_add' := fun P P' ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by simp [polyVal])
      map_smul' := fun t P ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by simp [polyVal]) }
  let S : V →ₗ[𝕜] C(closedBall z₀ ρ, 𝕜) :=
    { toFun := fun P ↦ ⟨fun z ↦ polyVal P.1 z.1, (continuous_polyVal P.1).comp continuous_subtypeVal⟩
      map_add' := fun P P' ↦ by ext z; simp [polyVal]
      map_smul' := fun t P ↦ by ext z; simp [polyVal] }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun P hP ↦ Subtype.ext ?_
    have h0 : (T P : ℂ → 𝕜) =ᵐ[μ] polyVal P.1 := MemLp.coeFn_toLp (memLp_polyVal P.1 z₀ ρ)
    have h1 : polyVal P.1 =ᵐ[μ] 0 := by
      rw [hP] at h0
      exact h0.symm.trans (Lp.coeFn_zero _ _ _)
    have h2 := Measure.eqOn_open_of_ae_eq h1 isOpen_ball (continuous_polyVal P.1).continuousOn
      continuousOn_const
    exact eq_zero_of_polyVal hρ fun z hz ↦ h2 hz
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_injective S T hT
  refine ⟨C, hC, fun P hP ↦ ?_⟩
  have hPV : P ∈ V := (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hP
  have h1 := h ⟨P, hPV⟩
  have h2 : ‖T ⟨P, hPV⟩‖ = (eLpNorm (polyVal P) 1 μ).toReal :=
    Lp.norm_toLp _ (memLp_polyVal P z₀ ρ)
  have h3 : ∀ᵐ z ∂μ, ‖polyVal P z‖ ≤ C * (eLpNorm (polyVal P) 1 μ).toReal := by
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦ ?_)
    rw [← h2]
    exact ((S ⟨P, hPV⟩).norm_coe_le_norm ⟨z, ball_subset_closedBall hz⟩).trans h1
  refine (eLpNorm_le_of_ae_bound (continuous_polyVal P).aestronglyMeasurable h3).trans ?_
  have h4 : eLpNorm (polyVal P) 1 μ ≠ ⊤ := (memLp_polyVal P z₀ ρ).eLpNorm_ne_top
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal h4]
  simp

/-- The display (1019-1023), for every polynomial of degree at most `d` and every `E ⊆ B`. -/
theorem exists_eLpNorm_top_le_split (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (z₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MvPolynomial (Fin 2) 𝕜, P.totalDegree ≤ d →
      ∀ E ⊆ ball z₀ ρ, eLpNorm (polyVal P) ⊤ (area.restrict (ball z₀ ρ)) ≤
        ENNReal.ofReal C * eLpNorm (polyVal P) 1 (area.restrict E) +
          ENNReal.ofReal C * area (ball z₀ ρ \ E) *
            eLpNorm (polyVal P) ⊤ (area.restrict (ball z₀ ρ)) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_top_le 𝕜 d z₀ hρ
  refine ⟨C, hC, fun P hP E hE ↦ (h P hP).trans ?_⟩
  have hc := continuous_polyVal P
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,
    eLpNorm_exponent_top hc.aestronglyMeasurable]
  calc ∫⁻ z in ball z₀ ρ, ‖polyVal P z‖ₑ ∂area
      ≤ ∫⁻ z in E ∪ ball z₀ ρ \ E, ‖polyVal P z‖ₑ ∂area := by rw [union_sdiff_cancel hE]
    _ ≤ ∫⁻ z in E, ‖polyVal P z‖ₑ ∂area + ∫⁻ z in ball z₀ ρ \ E, ‖polyVal P z‖ₑ ∂area :=
        lintegral_union_le _ _ _
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have h1 : ∀ᵐ z ∂area.restrict (ball z₀ ρ \ E), ‖polyVal P z‖ₑ ≤
            eLpNormEssSup (polyVal P) (area.restrict (ball z₀ ρ)) :=
          ae_restrict_of_ae_restrict_of_subset sdiff_subset ae_le_eLpNormEssSup
        refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
        rw [setLIntegral_const, mul_comm]

/-- The last term of the display is absorbed into the left-hand side (1024-1025): with the constant
`C` of the display, `‖P‖_{L^∞(B)} ≤ 2 C ‖P‖_{L¹(E)}` as soon as `C |B \ E| ≤ 1 / 2`. -/
theorem exists_eLpNorm_top_le_of_small (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (z₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MvPolynomial (Fin 2) 𝕜, P.totalDegree ≤ d →
      ∀ E ⊆ ball z₀ ρ, ENNReal.ofReal C * area (ball z₀ ρ \ E) ≤ 1 / 2 →
        eLpNorm (polyVal P) ⊤ (area.restrict (ball z₀ ρ)) ≤
          2 * (ENNReal.ofReal C * eLpNorm (polyVal P) 1 (area.restrict E)) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_top_le_split 𝕜 d z₀ hρ
  obtain ⟨C', -, h'⟩ := exists_eLpNorm_top_le 𝕜 d z₀ hρ
  refine ⟨C, hC, fun P hP E hE hs ↦ ?_⟩
  have h1 := (h P hP E hE).trans (add_le_add le_rfl (mul_le_mul' hs le_rfl))
  set x := eLpNorm (polyVal P) ⊤ (area.restrict (ball z₀ ρ))
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_polyVal P z₀ ρ).eLpNorm_ne_top) (h' P hP)
  have e : 1 / 2 * x = x / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
  have hx2 : x / 2 ≠ ⊤ := ENNReal.div_ne_top hx two_ne_zero
  rw [e] at h1
  nth_rewrite 1 [← ENNReal.add_halves x] at h1
  have h2 := (ENNReal.add_le_add_iff_right hx2).1 h1
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := mul_le_mul' le_rfl h2

open MvPolynomial in
/-- The real harmonic polynomials `hq` as polynomials in `x`, `y`. -/
@[expose] noncomputable def hqPoly (q : ℝ × ℂ × ℂ) : MvPolynomial (Fin 2) ℝ :=
  C q.1 + C q.2.1.re * X 0 + C (-q.2.1.im) * X 1 + C q.2.2.re * X 0 ^ 2 +
    C (-q.2.2.re) * X 1 ^ 2 + C (-2 * q.2.2.im) * (X 0 * X 1)

theorem polyVal_hqPoly (q : ℝ × ℂ × ℂ) (z : ℂ) : polyVal (hqPoly q) z = hq q z := by
  simp [polyVal, hqPoly, hq, pow_two]
  ring

open MvPolynomial in
theorem totalDegree_hqPoly (q : ℝ × ℂ × ℂ) : (hqPoly q).totalDegree ≤ 2 := by
  have h0 : ∀ (c : ℝ) (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ 2 →
      (C c * P).totalDegree ≤ 2 := fun c P hP ↦ by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact hP
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := fun i ↦ totalDegree_X i
  have h2 : ∀ i : Fin 2, (X i ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := fun i ↦
    (totalDegree_pow _ _).trans (by rw [hX])
  have hXX : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [hX, hX])
  have hadd : ∀ P P' : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 2 → P'.totalDegree ≤ 2 →
      (P + P').totalDegree ≤ 2 := fun P P' h h' ↦ (totalDegree_add _ _).trans (max_le h h')
  unfold hqPoly
  refine hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ ?_ ?_) ?_) ?_) ?_) (h0 _ _ hXX)
  · rw [totalDegree_C]; norm_num
  · exact h0 _ _ (by rw [hX]; norm_num)
  · exact h0 _ _ (by rw [hX]; norm_num)
  · exact h0 _ _ (h2 _)
  · exact h0 _ _ (h2 _)

end AKMW.Limit

end
