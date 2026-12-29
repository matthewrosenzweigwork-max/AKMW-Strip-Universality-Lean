module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.GramFactorization
public import AKMW.Lib.Processes.Area
public import AKMW.Defs.IsOrthonormalPoly

/-!
# Existence of orthonormal polynomials

If every nonzero polynomial of degree `< N` has finite and positive norm in `L²(w dA)`, then the
polynomials of degree `< N` have an orthonormal basis (paper 896-902, 1613-1614). The basis is read
off from a factorization `G = Bᴴ B` of the Gram matrix of the monomials.
-/

open MeasureTheory Matrix Polynomial
open scoped ENNReal ComplexConjugate ComplexOrder

public section

namespace AKMW.Processes

variable {w : ℂ → ℝ≥0∞} {N : ℕ}

/-- The polynomial with the coefficients `c k`, `k < N`, has degree less than `N`. -/
theorem degree_sum_coeff_lt (c : Fin N → ℂ) :
    (∑ k : Fin N, C (c k) * X ^ (k : ℕ) : ℂ[X]).degree < N :=
  degree_sum_fin_lt c

theorem eval_sum_coeff (c : Fin N → ℂ) (Z : ℂ) :
    (∑ k : Fin N, C (c k) * X ^ (k : ℕ) : ℂ[X]).eval Z = ∑ k : Fin N, c k * Z ^ (k : ℕ) := by
  simp [eval_finsetSum]

theorem sum_coeff_ne_zero {c : Fin N → ℂ} (hc : c ≠ 0) :
    (∑ k : Fin N, C (c k) * X ^ (k : ℕ) : ℂ[X]) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  intro h
  refine hj ?_
  have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff j) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using h1

/-- Existence of an orthonormal basis of the polynomials of degree `< N`. -/
theorem exists_isOrthonormalPoly (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (h : ∀ P : ℂ[X], P.degree < N → P ≠ 0 →
      0 < ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area ∧ ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area < ∞) :
    ∃ P : Fin N → ℂ[X], IsOrthonormalPoly w N P := by
  classical
  -- products of polynomials are integrable
  have hL2 (P : ℂ[X]) (hP : P.degree < N) :
      MemLp (fun Z ↦ P.eval Z * (Real.sqrt (w Z).toReal : ℂ)) 2 area := by
    have hm : AEStronglyMeasurable (fun Z ↦ P.eval Z * (Real.sqrt (w Z).toReal : ℂ)) area := by
      have := P.continuous.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ⟨hm.norm.pow 2, ?_⟩
    have h1 (Z : ℂ) : ‖‖P.eval Z * (Real.sqrt (w Z).toReal : ℂ)‖ ^ 2‖ₑ =
        ‖P.eval Z‖ₑ ^ 2 * w Z := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hfin Z),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [h1]
    by_cases hP0 : P = 0
    · simp [hP0]
    · exact (h P hP hP0).2
  have hint (P P' : ℂ[X]) (hP : P.degree < N) (hP' : P'.degree < N) :
      Integrable (fun Z ↦ P.eval Z * conj (P'.eval Z) * ((w Z).toReal : ℂ)) area := by
    refine ((hL2 P hP).integrable_mul (hL2 P' hP').star).congr (ae_of_all _ fun Z ↦ ?_)
    have h2 : ((Real.sqrt (w Z).toReal : ℝ) : ℂ) * (Real.sqrt (w Z).toReal : ℝ) =
        ((w Z).toReal : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [← h2]; ring
  set G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun l k ↦
    ∫ Z, Z ^ (k : ℕ) * conj (Z ^ (l : ℕ)) * ((w Z).toReal : ℂ) ∂area with hG
  have hmon (k l : Fin N) : Integrable
      (fun Z : ℂ ↦ Z ^ (k : ℕ) * conj (Z ^ (l : ℕ)) * ((w Z).toReal : ℂ)) area := by
    have h3 (k : Fin N) : (X ^ (k : ℕ) : ℂ[X]).degree < N := by
      rw [degree_X_pow]; exact_mod_cast k.2
    simpa using hint (X ^ (k : ℕ)) (X ^ (l : ℕ)) (h3 k) (h3 l)
  -- inner products of polynomials through the Gram matrix
  have hinner (c d : Fin N → ℂ) :
      ∫ Z, (∑ k : Fin N, C (c k) * X ^ (k : ℕ) : ℂ[X]).eval Z *
        conj ((∑ k : Fin N, C (d k) * X ^ (k : ℕ) : ℂ[X]).eval Z) * ((w Z).toReal : ℂ) ∂area =
      star d ⬝ᵥ (G *ᵥ c) := by
    have h4 (Z : ℂ) : (∑ k : Fin N, C (c k) * X ^ (k : ℕ) : ℂ[X]).eval Z *
        conj ((∑ k : Fin N, C (d k) * X ^ (k : ℕ) : ℂ[X]).eval Z) * ((w Z).toReal : ℂ) =
        ∑ l : Fin N, ∑ k : Fin N, conj (d l) * c k *
          (Z ^ (k : ℕ) * conj (Z ^ (l : ℕ)) * ((w Z).toReal : ℂ)) := by
      rw [eval_sum_coeff, eval_sum_coeff, map_sum, Finset.sum_mul_sum, Finset.sum_mul,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul]; ring
    simp_rw [h4]
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ (hmon k l).const_mul _]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hmon k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hG, Matrix.of_apply, Complex.star_def]; ring
  have hpos : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
    · ext l k
      rw [conjTranspose_apply, hG, Matrix.of_apply, Matrix.of_apply, Complex.star_def,
        ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring
    · rw [← hinner c c]
      set P : ℂ[X] := ∑ k : Fin N, C (c k) * X ^ (k : ℕ) with hPdef
      have h5 := h P (degree_sum_coeff_lt c) (sum_coeff_ne_zero hc)
      have h6 (Z : ℂ) : P.eval Z * conj (P.eval Z) * ((w Z).toReal : ℂ) =
          (((‖P.eval Z‖ₑ ^ 2 * w Z).toReal : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm]
      simp_rw [h6]
      have hPm := P.continuous.measurable
      rw [integral_complex_ofReal, integral_toReal (by fun_prop) (ae_of_all _ fun Z ↦
        (ENNReal.mul_ne_top (by finiteness) (hfin Z)).lt_top), Complex.zero_lt_real]
      exact ENNReal.toReal_pos h5.1.ne' h5.2.ne
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hpos.posSemidef
  have hBu : IsUnit B.det := by
    have h7 := (isUnit_iff_isUnit_det _).1 hpos.isUnit
    rw [hB, det_mul] at h7
    exact isUnit_of_mul_isUnit_right h7
  refine ⟨fun j ↦ ∑ k : Fin N, C (B⁻¹ k j) * X ^ (k : ℕ),
    fun j ↦ degree_sum_coeff_lt fun k ↦ B⁻¹ k j, fun i j ↦ ?_⟩
  rw [hinner (fun k ↦ B⁻¹ k i) (fun k ↦ B⁻¹ k j)]
  have h8 : (B⁻¹)ᴴ * (G * B⁻¹) = 1 := by
    rw [hB, Matrix.mul_assoc, mul_nonsing_inv _ hBu, Matrix.mul_one, ← conjTranspose_mul,
      mul_nonsing_inv _ hBu, conjTranspose_one]
  have h9 := congrFun (congrFun h8 j) i
  rw [Matrix.one_apply] at h9
  simp only [eq_comm (a := i)]
  rw [← h9]
  rfl

end AKMW.Processes

end
