module

public import AKMW.Defs.Pull
public import AKMW.Lib.Dbar.Degree
public import AKMW.Lib.Dbar.Hormander
public import AKMW.Lib.Dbar.PsiLap
public import AKMW.Lib.Limit.Along
public import AKMW.Lib.Limit.MNFormula

/-!
# Entire functions in `L²(e^{-Ψ_N})` belong to `𝒫_N` (1527-1546)

If `g` is entire and `∫ |g|² e^{-Ψ_N} dA < ∞`, then `e^{H_N} g` is a polynomial of degree at most
`N - 2`, so `g ∈ 𝒫_N`. Moreover `M_N ≤ e^{-Ψ_N}` almost everywhere on `ℂ` (`eq:trivial`).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s θ : ℝ} {N : ℕ} {a : ℂ} {g : ℂ → ℂ}

theorem exp_neg_PsiN (z : ℂ) : Real.exp (-PsiN Q σ N a s θ z) =
    ‖exp (HN Q N a s θ z)‖ ^ 2 * Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal)) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, PsiN]
  congr 1; push_cast; ring

/-- (1530-1533): in the original coordinate, `∫ |e^{H_N} g|² e^{-N φ} < ∞`. -/
theorem lintegral_chartInv (hs : s ≠ 0) :
    ∫⁻ Z, ‖exp (HN Q N a s θ (chartInv a s θ Z)) * g (chartInv a s θ Z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ Z).toReal))) ∂area =
      ENNReal.ofReal (s ^ 2) * ∫⁻ z, ‖g z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) ∂area := by
  rw [← lintegral_chart a hs θ]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  simp only [chartInv_chart hs]
  rw [exp_neg_PsiN, enorm_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm (exp _), ENNReal.ofReal_pow (norm_nonneg _)]
  ring

/-- (1527-1543): `h_{N,R} ∈ 𝒫_N`, with degree at most `N - 2`. -/
theorem exists_pull_eq (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hN : 0 < N) (hs : 0 < s)
    (hg : Differentiable ℂ g)
    (hfin : ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) ∂area < ⊤) :
    ∃ P : Polynomial ℂ, P.degree < ((N - 1 : ℕ) : WithBot ℕ) ∧
      ∀ z, pull Q N a s θ P z = g z := by
  obtain ⟨r, C, hr, hC⟩ := exists_hatQ_le_log hset
  set G : ℂ → ℂ := fun Z ↦ exp (HN Q N a s θ (chartInv a s θ Z)) * g (chartInv a s θ Z) with hG
  have hinv : Differentiable ℂ (chartInv a s θ) := by unfold chartInv; fun_prop
  have hGd : Differentiable ℂ G :=
    ((differentiable_HN.comp hinv).cexp).mul (hg.comp hinv)
  have h1 : ∫⁻ Z, ‖G Z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ Z).toReal))) ∂area < ⊤ := by
    rw [lintegral_chartInv hs.ne']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hm : MeasurableSet {w : ℂ | r ≤ ‖w‖} := measurableSet_le measurable_const measurable_norm
  have hi : IntegrableOn (fun w ↦ ‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) {w | r ≤ ‖w‖} area := by
    have hGc := hGd.continuous
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w ↦ by positivity)]
    calc ∫⁻ w in {w | r ≤ ‖w‖}, ENNReal.ofReal (‖G w‖ ^ 2 * (‖w‖ ^ (2 * N))⁻¹) ∂area
        ≤ ∫⁻ w in {w | r ≤ ‖w‖}, ENNReal.ofReal (Real.exp (N * C)) * (‖G w‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ w).toReal)))) ∂area := by
          refine setLIntegral_mono' hm fun w hw ↦ ?_
          have hw0 : 0 < ‖w‖ := by linarith [mem_setOf_eq ▸ hw]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
            mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
          have h2 : (‖w‖ ^ (2 * N))⁻¹ = Real.exp (-(N * (2 * Real.log ‖w‖))) := by
            rw [Real.exp_neg, show N * (2 * Real.log ‖w‖) = ((2 * N : ℕ) : ℝ) * Real.log ‖w‖ by
              push_cast; ring, Real.exp_nat_mul, Real.exp_log hw0]
          rw [h2, Real.exp_le_exp]
          have h3 := mul_le_mul_of_nonneg_left (hC w hw) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
          linarith
      _ ≤ ENNReal.ofReal (Real.exp (N * C)) * ∫⁻ w, ‖G w‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ w).toReal))) ∂area := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr; exact Measure.restrict_le_self
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
  obtain ⟨P, hP, hPe⟩ := exists_polynomial_of_integrableOn hGd hN (by linarith)
    (integrableOn_area_iff.1 hi)
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  refine ⟨Polynomial.C ((s : ℂ)⁻¹) * P,
    (Polynomial.degree_C_mul (inv_ne_zero hs')).trans_lt hP, fun z ↦ ?_⟩
  have h4 : P.eval (chart a s θ z) = exp (HN Q N a s θ z) * g z := by
    have := congrFun hPe (chart a s θ z)
    simp only [hG, chartInv_chart hs.ne'] at this
    exact this.symm
  rw [pull, Polynomial.eval_mul, Polynomial.eval_C, h4, exp_neg]
  field_simp [exp_ne_zero]

/-- `M_N ≤ e^{-Ψ_N}` almost everywhere (1545, `eq:trivial`). -/
theorem ae_MN_le (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) {lam : ℝ≥0∞}
    (hl : FreeSetting Q σ D ∨ lam = ⊤) (a : ℂ) (hs : s ≠ 0) (θ : ℝ) :
    ∀ᵐ z ∂area, MN Q (weight Q σ D N lam) N a s θ z ≤
      ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) := by
  have h1 : ∀ᵐ Z ∂area, weight Q σ D N lam Z ≤ expWeight (hatQ Q σ) N Z := by
    rcases hset with h | h
    · exact (Potential.variational univ (.inl ⟨h, rfl⟩)).2.2 N lam (.inl rfl)
    · rcases hl with h' | h'
      · exact (Potential.variational univ (.inl ⟨h', rfl⟩)).2.2 N lam (.inl rfl)
      · exact (Potential.variational D (.inr ⟨h, rfl⟩)).2.2 N lam (.inr h')
  obtain ⟨P, hP, hPQ, -⟩ := Potential.exists_isMinimizer hset
  have h2 : ∀ Z, hatQ Q σ Z = ((hatQ Q σ Z).toReal : EReal) := fun Z ↦ by
    rw [← hPQ, hP.hatQ_eq, EReal.toReal_coe]
  have h3 := area_preimage_chart a hs θ (ae_iff.1 h1)
  have h4 : ∀ᵐ z ∂area, weight Q σ D N lam (chart a s θ z) ≤
      expWeight (hatQ Q σ) N (chart a s θ z) := ae_iff.2 h3
  filter_upwards [h4] with z hz
  rw [MN]
  refine (mul_le_mul' le_rfl hz).trans_eq ?_
  rw [exp_mul_expWeight (h2 _), PsiN]
  congr 2; ring

end AKMW.Dbar

end
