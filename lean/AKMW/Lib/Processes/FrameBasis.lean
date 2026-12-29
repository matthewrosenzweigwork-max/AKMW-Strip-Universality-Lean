module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Polynomial.Basic
public import AKMW.Lib.Processes.KPointDet

/-!
# The rescaled orthonormal basis (paper 1613-1617)

For an orthonormal basis `p_j` of the polynomials of degree `< N` in `L²(w_N dA)`, the functions
`q_j = s_N (p_j ∘ ζ_N) e^{-H_N}` form an orthonormal basis of the space `𝒫_N` of (1086-1087), the
image of the polynomials of degree `< N`, in `L²(M_N dA)`.
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace AKMW.Processes

variable {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]} {s : ℝ}

/-- The change of variables `Z = ζ_N(z)` preserves inner products (1081-1087, polarized). -/
theorem integral_pull_mul_conj (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (hs : 0 < s)
    (θ : ℝ) (p q : ℂ[X]) :
    ∫ z, pull Q N a s θ p z * conj (pull Q N a s θ q z) * ((MN Q w N a s θ z).toReal : ℂ) ∂area =
      ∫ Z, p.eval Z * conj (q.eval Z) * ((w Z).toReal : ℂ) ∂area := by
  set h : ℂ → ℂ := fun Z ↦ p.eval Z * conj (q.eval Z) * ((w Z).toReal : ℂ) with hh
  have h1 (z : ℂ) : pull Q N a s θ p z * conj (pull Q N a s θ q z) *
      ((MN Q w N a s θ z).toReal : ℂ) = ((s ^ 2 : ℝ) : ℂ) * h (chart a s θ z) := by
    set H := HN Q N a s θ z with hH
    have h2 : Complex.exp (-H) * conj (Complex.exp (-H)) * (Real.exp (2 * H.re) : ℂ) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      have h3 : -H + conj (-H) + ((2 * H.re : ℝ) : ℂ) = 0 := by
        rw [map_neg]
        have := Complex.add_conj H
        push_cast at this ⊢
        linear_combination -this
      rw [h3, Complex.exp_zero]
    rw [pull, pull, MN, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← hH, hh]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast at h2 ⊢
    linear_combination (s : ℂ) ^ 2 * p.eval (chart a s θ z) * conj (q.eval (chart a s θ z)) *
      ((w (chart a s θ z)).toReal : ℂ) * h2
  have h4 := integral_map_equiv (μ := area) (Limit.chartHomeo a hs.ne' θ).toMeasurableEquiv h
  have h5 : ⇑(Limit.chartHomeo a hs.ne' θ).toMeasurableEquiv = chart a s θ := rfl
  rw [h5, Limit.map_chart_area a hs.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at h4
  simp_rw [h1]
  rw [integral_const_mul, ← h4, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- The functions `q_j` are orthonormal for `M_N dA`. -/
theorem integral_pull_orthonormal (Q : ℂ → EReal) (hP : IsOrthonormalPoly w N P) (a : ℂ)
    (hs : 0 < s) (θ : ℝ) (i j : Fin N) :
    ∫ z, pull Q N a s θ (P i) z * conj (pull Q N a s θ (P j) z) *
      ((MN Q w N a s θ z).toReal : ℂ) ∂area = if i = j then 1 else 0 := by
  rw [integral_pull_mul_conj Q w N a hs θ]
  exact hP.2 i j

/-- Orthonormal polynomials are linearly independent. -/
theorem linearIndependent_of_isOrthonormalPoly (hw : Measurable w) (hP : IsOrthonormalPoly w N P) :
    LinearIndependent ℂ P := by
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have hint (j : Fin N) : Integrable
      (fun Z ↦ g j * ((P j).eval Z * conj ((P i).eval Z) * ((w Z).toReal : ℂ))) area := by
    refine Integrable.const_mul ?_ _
    refine ((memLp_orthoFun hw hP j).integrable_mul (memLp_orthoFun hw hP i).star).congr
      (ae_of_all _ fun Z ↦ ?_)
    exact orthoFun_mul_star w P j i Z
  have h1 : ∫ Z, ∑ j, g j * ((P j).eval Z * conj ((P i).eval Z) * ((w Z).toReal : ℂ)) ∂area =
      g i := by
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    simp_rw [integral_const_mul, hP.2 _ i]
    simp
  have h2 (Z : ℂ) : ∑ j, g j * ((P j).eval Z * conj ((P i).eval Z) * ((w Z).toReal : ℂ)) = 0 := by
    have h3 := congrArg (fun p : ℂ[X] ↦ p.eval Z) hg
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_zero] at h3
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h3, zero_mul, zero_mul]
  simp_rw [h2] at h1
  rw [← h1, integral_zero]

/-- Orthonormal polynomials span the polynomials of degree `< N`. -/
theorem span_of_isOrthonormalPoly (hw : Measurable w) (hP : IsOrthonormalPoly w N P) :
    Submodule.span ℂ (range P) = degreeLT ℂ N := by
  have := (degreeLTEquiv ℂ N).symm.finiteDimensional
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mem_degreeLT.2 (hP.1 j)
  · rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalPoly hw hP),
      (degreeLTEquiv ℂ N).finrank_eq, Module.finrank_fin_fun, Fintype.card_fin]

/-- The space `𝒫_N` in `L²(M_N dA)`: the image of the polynomials of degree `< N` under
`P ↦ s_N (P ∘ ζ_N) e^{-H_N}` (1086-1087). It consists of the classes in `L²(M_N dA)` that have a
representative `pull p` with `deg p < N`; this is the full image if all these `pull p` are in
`L²(M_N dA)`, as is the case for `s > 0` and a measurable, everywhere finite weight that has an
orthonormal basis (`IsOrthonormalPoly`; see `memLp_pull`). -/
def pullSpace (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) :
    Submodule ℂ (Lp ℂ 2 (area.withDensity (MN Q w N a s θ))) where
  carrier := {F | ∃ p : ℂ[X], p.degree < N ∧
    F =ᵐ[area.withDensity (MN Q w N a s θ)] pull Q N a s θ p}
  zero_mem' := ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe N, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (area.withDensity (MN Q w N a s θ))] with z hz
    rw [hz]; simp [pull]⟩
  add_mem' := by
    rintro F G ⟨p, hp, hF⟩ ⟨q, hq, hG⟩
    refine ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), ?_⟩
    filter_upwards [Lp.coeFn_add F G, hF, hG] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp only [pull, eval_add]; ring
  smul_mem' := by
    rintro c F ⟨p, hp, hF⟩
    refine ⟨c • p, (degree_smul_le _ _).trans_lt hp, ?_⟩
    filter_upwards [Lp.coeFn_smul c F, hF] with z h1 h2
    rw [h1, Pi.smul_apply, h2]
    simp only [pull, eval_smul, smul_eq_mul]; ring

theorem mem_pullSpace {Q : ℂ → EReal} {a : ℂ} {θ : ℝ}
    {F : Lp ℂ 2 (area.withDensity (MN Q w N a s θ))} :
    F ∈ pullSpace Q w N a s θ ↔ ∃ p : ℂ[X], p.degree < N ∧
      F =ᵐ[area.withDensity (MN Q w N a s θ)] pull Q N a s θ p := Iff.rfl

/-- The inner products of `L²(M_N dA)` as integrals against `dA`. -/
theorem integral_withDensity_MN (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞) (Q : ℂ → EReal)
    (a : ℂ) (θ : ℝ) (f : ℂ → ℂ) :
    ∫ z, f z ∂area.withDensity (MN Q w N a s θ) =
      ∫ z, f z * ((MN Q w N a s θ z).toReal : ℂ) ∂area := by
  have hm : Measurable (MN Q w N a s θ) := by
    have h1 : Continuous (HN Q N a s θ) := by unfold HN; fun_prop
    have h2 : Measurable fun z ↦ w (chart a s θ z) :=
      hw.comp (Limit.continuous_chart a s θ).measurable
    exact (Complex.continuous_re.comp h1).measurable.const_mul 2 |>.exp.ennreal_ofReal.mul h2
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun z ↦
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)).lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [Complex.real_smul]
  ring

/-- The functions `q_j` are in `L²(M_N dA)`. -/
theorem memLp_pull (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞) (hP : IsOrthonormalPoly w N P)
    (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) (j : Fin N) :
    MemLp (pull Q N a s θ (P j)) 2 (area.withDensity (MN Q w N a s θ)) := by
  have hm : Measurable (pull Q N a s θ (P j)) := by
    have h1 : Continuous fun z ↦ (P j).eval (chart a s θ z) :=
      (P j).continuous.comp (Limit.continuous_chart a s θ)
    have h2 : Continuous (pull Q N a s θ (P j)) := by unfold pull HN; fun_prop
    exact h2.measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have h1 : Integrable (fun z ↦ pull Q N a s θ (P j) z * conj (pull Q N a s θ (P j) z))
      (area.withDensity (MN Q w N a s θ)) := by
    by_contra h
    have h2 := integral_pull_orthonormal Q hP a hs θ j j
    rw [← integral_withDensity_MN hw hfin, integral_undef h] at h2
    simp at h2
  refine h1.norm.congr (ae_of_all _ fun z ↦ ?_)
  simp [sq]

/-- Source 1613-1617: the functions `q_j = s_N (p_j ∘ ζ_N) e^{-H_N}` form an orthonormal basis of
`𝒫_N` in `L²(M_N dA)`. -/
theorem exists_orthonormalBasis_pull (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    ∃ b : OrthonormalBasis (Fin N) ℂ (pullSpace Q w N a s θ), ∀ j,
      ((b j : Lp ℂ 2 (area.withDensity (MN Q w N a s θ))) : ℂ → ℂ)
        =ᵐ[area.withDensity (MN Q w N a s θ)] pull Q N a s θ (P j) := by
  set μ := area.withDensity (MN Q w N a s θ) with hμ
  have hL (j : Fin N) := memLp_pull hw hfin hP Q a hs θ j
  set v : Fin N → pullSpace Q w N a s θ := fun j ↦
    ⟨(hL j).toLp _, P j, hP.1 j, (hL j).coeFn_toLp⟩ with hv
  have hvj (j : Fin N) : ((v j : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] pull Q N a s θ (P j) :=
    (hL j).coeFn_toLp
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner, L2.inner_def]
    have h1 : ∫ z, ⟪(v i : Lp ℂ 2 μ) z, (v j : Lp ℂ 2 μ) z⟫_ℂ ∂μ =
        ∫ z, pull Q N a s θ (P j) z * conj (pull Q N a s θ (P i) z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hvj i, hvj j] with z h2 h3
      rw [h2, h3, RCLike.inner_apply]
    rw [h1, integral_withDensity_MN hw hfin, integral_pull_orthonormal Q hP a hs θ j i]
    simp only [eq_comm]
  -- every element is a combination of the `v j`
  have hspan (p : ℂ[X]) (hp : p ∈ Submodule.span ℂ (range P)) :
      ∃ G ∈ Submodule.span ℂ (range v), ((G : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] pull Q N a s θ p := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨v j, Submodule.subset_span (mem_range_self j), hvj j⟩
    | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with z hz
      rw [Submodule.coe_zero, hz]; simp [pull]
    | add x y _ _ hx hy =>
      obtain ⟨F, hF, hFx⟩ := hx
      obtain ⟨G, hG, hGy⟩ := hy
      refine ⟨F + G, Submodule.add_mem _ hF hG, ?_⟩
      filter_upwards [Lp.coeFn_add (F : Lp ℂ 2 μ) G, hFx, hGy] with z h1 h2 h3
      rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3]
      simp only [pull, eval_add]; ring
    | smul c x _ hx =>
      obtain ⟨F, hF, hFx⟩ := hx
      refine ⟨c • F, Submodule.smul_mem _ c hF, ?_⟩
      filter_upwards [Lp.coeFn_smul c (F : Lp ℂ 2 μ), hFx] with z h1 h2
      rw [Submodule.coe_smul, h1, Pi.smul_apply, h2]
      simp only [pull, eval_smul, smul_eq_mul]; ring
  have htop : ⊤ ≤ Submodule.span ℂ (range v) := by
    rintro F -
    obtain ⟨p, hp, hF⟩ := F.2
    obtain ⟨G, hG, hGp⟩ := hspan p (by
      rw [span_of_isOrthonormalPoly hw hP]; exact mem_degreeLT.2 hp)
    have h1 : F = G := Subtype.ext (Lp.ext (hF.trans hGp.symm))
    rwa [h1]
  refine ⟨OrthonormalBasis.mk hon htop, fun j ↦ ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact hvj j

end AKMW.Processes

end
