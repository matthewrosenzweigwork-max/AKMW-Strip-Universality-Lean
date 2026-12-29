module

public import AKMW.Lib.Dbar.InPN
public import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The remark on `ε |z|²` (1452-1455)

"Adding `ε|z|²` to `Ψ_N`, however small `ε > 0`, would destroy the degree constraint. Indeed, after
multiplication by `e^{H_N}`, the resulting space would contain polynomials of every degree."
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s θ : ℝ} {N : ℕ} {a : ℂ}

/-- `∫ |P|² e^{-ε|z|²} dA < ∞` for every polynomial `P`. -/
theorem integrable_polynomial_gaussian (P : Polynomial ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun z : ℂ ↦ ‖P.eval z‖ ^ 2 * Real.exp (-ε * ‖z‖ ^ 2) := by
  set n := P.natDegree + 1 with hn
  have hi : Integrable fun z : ℂ ↦ ∑ i ∈ Finset.range n,
      (n * ‖P.coeff i‖ ^ 2) * (‖z‖ ^ (2 * i) * Real.exp (-ε * ‖z‖ ^ 2)) :=
    integrable_finsetSum _ fun i _ ↦
      (TauCeti.integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := ℂ) hε i).const_mul _
  refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖P.eval z‖ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * ‖z‖ ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
  have h2 : ‖P.eval z‖ ^ 2 ≤ n * ∑ i ∈ Finset.range n, (‖P.coeff i‖ * ‖z‖ ^ i) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun i ↦ ‖P.coeff i‖ * ‖z‖ ^ i)
  calc _ ≤ (n * ∑ i ∈ Finset.range n, (‖P.coeff i‖ * ‖z‖ ^ i) ^ 2) * Real.exp (-ε * ‖z‖ ^ 2) := by
        gcongr
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm i 2]; ring

/-- (1452-1455): for every `ε > 0` and every polynomial `P`, the entire function `e^{-H_N} P` belongs
to `L²(e^{-Ψ_N - ε|z|²} dA)`. -/
theorem lintegral_remark_lt_top (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) (a : ℂ)
    (s θ : ℝ) {ε : ℝ} (hε : 0 < ε) (P : Polynomial ℂ) :
    Differentiable ℂ (fun z ↦ exp (-HN Q N a s θ z) * P.eval z) ∧
      ∫⁻ z, ‖exp (-HN Q N a s θ z) * P.eval z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ∂area < ⊤ := by
  refine ⟨differentiable_HN.neg.cexp.mul P.differentiable, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ Z, m ≤ (hatQ Q σ Z).toReal := by
    obtain ⟨T, hT, hTQ, -⟩ := Potential.exists_isMinimizer hset
    obtain ⟨m, hm⟩ := hT.exists_le_realHat
    exact ⟨m, fun Z ↦ by rw [← hTQ, hT.toReal_hatQ]; exact hm Z⟩
  have hi := (integrable_polynomial_gaussian P hε).const_mul (Real.exp (-(N * m)))
  have hle : ∀ z, ‖exp (-HN Q N a s θ z) * P.eval z‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-(N * m)) * (‖P.eval z‖ ^ 2 * Real.exp (-ε * ‖z‖ ^ 2))) := fun z ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2)) =
        Real.exp (2 * (HN Q N a s θ z).re) *
          Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal)) * Real.exp (-ε * ‖z‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, PsiN]; congr 1; ring
    have h2 : ‖exp (-HN Q N a s θ z)‖ ^ 2 * Real.exp (2 * (HN Q N a s θ z).re) = 1 := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, neg_re]
      rw [Real.exp_eq_one_iff]; push_cast; ring
    have h3 : Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal)) ≤ Real.exp (-(N * m)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      gcongr; exact hm _
    calc _ = ‖exp (-HN Q N a s θ z)‖ ^ 2 * Real.exp (2 * (HN Q N a s θ z).re) *
          (Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal)) *
            (‖P.eval z‖ ^ 2 * Real.exp (-ε * ‖z‖ ^ 2))) := by
          rw [h1, norm_mul, mul_pow]; ring
      _ ≤ _ := by rw [h2, one_mul]; gcongr
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_area']
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.lintegral_lt_top

/-- The degree constraint is lost (1453-1455): with `Ψ_N` alone, every entire function in the
weighted space belongs to `𝒫_N` (for the degree bound `N - 2` see `exists_pull_eq` and
`power_series_argument`); with `Ψ_N + ε|z|²`, for every `d` the space contains `e^{-H_N} P` with
`deg P = d`, and it contains entire functions outside `𝒫_N`. -/
theorem degree_constraint_lost (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hN : 0 < N) (a : ℂ)
    (hs : 0 < s) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ g : ℂ → ℂ, Differentiable ℂ g →
      ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) ∂area < ⊤ →
        ∃ P : Polynomial ℂ, P.degree < N ∧ pull Q N a s θ P = g) ∧
    (∀ d : ℕ, ∃ P : Polynomial ℂ, P.natDegree = d ∧
      ∫⁻ z, ‖exp (-HN Q N a s θ z) * P.eval z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ∂area < ⊤) ∧
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∫⁻ z, ‖g z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ∂area < ⊤ ∧
      ∀ P : Polynomial ℂ, P.degree < N → pull Q N a s θ P ≠ g := by
  refine ⟨fun g hg hfin ↦ ?_, fun d ↦ ⟨Polynomial.X ^ d, Polynomial.natDegree_X_pow d,
    (lintegral_remark_lt_top hset N a s θ hε _).2⟩, ?_⟩
  · obtain ⟨P, hP, hPg⟩ := exists_pull_eq hset hN hs hg hfin
    exact ⟨P, hP.trans_le (by exact_mod_cast Nat.sub_le _ _), funext hPg⟩
  · refine ⟨_, (lintegral_remark_lt_top hset N a s θ hε (Polynomial.X ^ N)).1,
      (lintegral_remark_lt_top hset N a s θ hε (Polynomial.X ^ N)).2, fun P hP hcon ↦ ?_⟩
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    set L : Polynomial ℂ := Polynomial.C (s * exp (θ * I)) * Polynomial.X + Polynomial.C a with hL
    have h1 : Polynomial.C (s : ℂ) * P.comp L = Polynomial.X ^ N := by
      refine Polynomial.funext fun z ↦ ?_
      have h2 := congrFun hcon z
      simp only [pull] at h2
      rw [mul_comm (exp _)] at h2
      have h3 := mul_right_cancel₀ (exp_ne_zero _) h2
      have h4 : L.eval z = chart a s θ z := by simp [hL, chart, add_comm]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, h4]
      exact h3
    have h5 : (P.comp L).natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have : L.natDegree ≤ 1 := Polynomial.natDegree_linear_le
      calc _ ≤ P.natDegree * 1 := by gcongr
        _ = _ := mul_one _
    have h6 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_C_mul hs', Polynomial.natDegree_X_pow] at h6
    have h7 : P.natDegree < N := by
      rcases eq_or_ne P 0 with rfl | hP0
      · simpa using hN
      · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP
    omega

end AKMW.Dbar

end
