module

public import AKMW.Defs.GibbsDensity
public import AKMW.Defs.Partition
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The interaction as a Vandermonde determinant

`∏_{i ≠ j} |x_i - x_j| = |det V(x)|²`, and evaluation matrices of polynomials of degree less than
`N` are the product of the coefficient matrix with the Vandermonde matrix.
-/

open Matrix Finset
open scoped ENNReal

public section

namespace AKMW.Processes

variable {N : ℕ}

/-- The interaction is the square of the modulus of the Vandermonde determinant. -/
theorem interaction_eq_ofReal (x : Fin N → ℂ) :
    interaction x = ENNReal.ofReal (‖(vandermonde x).det‖ ^ 2) := by
  have h1 : ‖(vandermonde x).det‖ ^ 2 = ∏ i, ∏ j ∈ {i}ᶜ, ‖x j - x i‖ := by
    rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i ↦ ‖x j - x i‖, det_vandermonde, norm_prod,
      ← prod_pow]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [norm_prod, ← prod_pow]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (x i) (x j), sq]
  have h2 : ∏ e ∈ (univ : Finset (Fin N)).offDiag, ‖x e.1 - x e.2‖ =
      ∏ i, ∏ j ∈ {i}ᶜ, ‖x j - x i‖ := by
    rw [prod_sigma']
    refine prod_nbij' (fun e ↦ ⟨e.2, e.1⟩) (fun e ↦ (e.2, e.1)) ?_ ?_ ?_ ?_ ?_ <;> simp
  rw [h1, ← h2, ENNReal.ofReal_prod_of_nonneg fun e _ ↦ norm_nonneg _, interaction]
  exact prod_congr rfl fun e _ ↦ (ofReal_norm _).symm

/-- The evaluation matrix of polynomials of degree less than `N` is the product of the coefficient
matrix and the Vandermonde matrix. -/
theorem det_eval_eq (P : Fin N → Polynomial ℂ) (hP : ∀ j, (P j).degree < N) (x : Fin N → ℂ) :
    (Matrix.of fun i j ↦ (P i).eval (x j)).det =
      (Matrix.of fun i m : Fin N ↦ (P i).coeff m).det * (vandermonde x).det := by
  rw [← det_transpose (vandermonde x), ← det_mul]
  congr 1
  ext i j
  have hN : 0 < N := i.pos
  have hd : (P i).natDegree < N := by
    by_cases h0 : P i = 0
    · simpa [h0] using hN
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 (hP i)
  rw [Matrix.mul_apply, of_apply, Polynomial.eval_eq_sum_range' hd,
    ← Fin.sum_univ_eq_sum_range fun m ↦ (P i).coeff m * x j ^ m]
  simp [vandermonde_apply]

/-- The squared evaluation determinant is a constant multiple of the interaction. -/
theorem ofReal_norm_det_eval_sq (P : Fin N → Polynomial ℂ) (hP : ∀ j, (P j).degree < N)
    (x : Fin N → ℂ) :
    ENNReal.ofReal (‖(Matrix.of fun i j ↦ (P i).eval (x j)).det‖ ^ 2) =
      ENNReal.ofReal (‖(Matrix.of fun i m : Fin N ↦ (P i).coeff m).det‖ ^ 2) * interaction x := by
  rw [det_eval_eq P hP, norm_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
    interaction_eq_ofReal]

end AKMW.Processes

end
