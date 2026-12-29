module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import AKMW.Defs.Dbar
public import AKMW.Defs.Dz

/-!
# The derivatives at the diagonal (paper 1597-1601)

For `L(z, w) = G(z, w̄)` with `G` entire on `ℂ²` and `l(z) = L(z, z)`:
`∂_z^j ∂̄_w^k L(z₀, z₀) = ∂^j ∂̄^k l(z₀)`. The kernel convergence uses the identity theorem
`eq_of_diag_eq` instead.
-/

open Complex
open scoped ComplexConjugate

public section

namespace AKMW.Assembly

variable {G : ℂ × ℂ → ℂ}

/-- The derivative of an entire function on `ℂ²` in the direction `e`. -/
@[expose] noncomputable def dirDeriv (e : ℂ × ℂ) (G : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fun x ↦ fderiv ℂ G x e

theorem differentiable_dirDeriv (e : ℂ × ℂ) (hG : Differentiable ℂ G) :
    Differentiable ℂ (dirDeriv e G) := by
  have h1 : AnalyticOnNhd ℂ G Set.univ :=
    hG.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  exact fun x ↦ (h1.fderiv x trivial).differentiableAt.clm_apply (differentiableAt_const e)

theorem differentiable_dirDeriv_iterate (e : ℂ × ℂ) (hG : Differentiable ℂ G) (k : ℕ) :
    Differentiable ℂ ((dirDeriv e)^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact differentiable_dirDeriv e ih

/-- The real derivative along a real affine map `z ↦ A z + c`. -/
theorem fderiv_comp_real (hG : Differentiable ℂ G) (A : ℂ →L[ℝ] ℂ × ℂ) (c : ℂ × ℂ) (z u : ℂ) :
    fderiv ℝ (fun z ↦ G (A z + c)) z u = fderiv ℂ G (A z + c) (A u) := by
  have h1 : HasFDerivAt (fun z ↦ A z + c) A z := A.hasFDerivAt.add_const c
  have h2 := ((hG (A z + c)).hasFDerivAt.restrictScalars ℝ).comp z h1
  rw [show (fun z ↦ G (A z + c)) = G ∘ fun z ↦ A z + c from rfl, h2.fderiv]
  rfl

theorem fderiv_pair (x : ℂ × ℂ) (u v : ℂ) :
    fderiv ℂ G x (u, v) = u * dirDeriv (1, 0) G x + v * dirDeriv (0, 1) G x := by
  have h1 : ((u, v) : ℂ × ℂ) = u • ((1, 0) : ℂ × ℂ) + v • ((0, 1) : ℂ × ℂ) := by simp
  rw [h1, map_add, map_smul, map_smul]; rfl

/-- `∂̄_w` of `G(z, w̄)`. -/
theorem dbar_snd (hG : Differentiable ℂ G) (z : ℂ) :
    dbar (fun w ↦ G (z, conj w)) = fun w ↦ dirDeriv (0, 1) G (z, conj w) := by
  funext w
  have h1 (u : ℂ) : fderiv ℝ (fun w ↦ G (z, conj w)) w u = fderiv ℂ G (z, conj w) (0, conj u) := by
    have h2 := fderiv_comp_real hG ((0 : ℂ →L[ℝ] ℂ).prod (conjCLE : ℂ →L[ℝ] ℂ)) (z, 0) w u
    simpa using h2
  rw [dbar, h1, h1, fderiv_pair, fderiv_pair]
  simp only [map_one, conj_I]
  linear_combination (-(dirDeriv (0, 1) G (z, conj w)) / 2) * I_mul_I

/-- `∂_z` of `G(z, c)`. -/
theorem dz_fst (hG : Differentiable ℂ G) (c : ℂ) :
    dz (fun z ↦ G (z, c)) = fun z ↦ dirDeriv (1, 0) G (z, c) := by
  funext z
  have h1 (u : ℂ) : fderiv ℝ (fun z ↦ G (z, c)) z u = fderiv ℂ G (z, c) (u, 0) := by
    have h2 := fderiv_comp_real hG ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) (0, c) z u
    simpa using h2
  rw [dz, h1, h1, fderiv_pair, fderiv_pair]
  linear_combination (-(dirDeriv (1, 0) G (z, c)) / 2) * I_mul_I

theorem fderiv_diag (hG : Differentiable ℂ G) (z u : ℂ) :
    fderiv ℝ (fun z ↦ G (z, conj z)) z u = fderiv ℂ G (z, conj z) (u, conj u) := by
  have h2 := fderiv_comp_real hG ((ContinuousLinearMap.id ℝ ℂ).prod (conjCLE : ℂ →L[ℝ] ℂ)) 0 z u
  simpa using h2

/-- `∂̄` of `l(z) = G(z, z̄)`. -/
theorem dbar_diag (hG : Differentiable ℂ G) :
    dbar (fun z ↦ G (z, conj z)) = fun z ↦ dirDeriv (0, 1) G (z, conj z) := by
  funext z
  rw [dbar, fderiv_diag hG, fderiv_diag hG, fderiv_pair, fderiv_pair]
  simp only [map_one, conj_I]
  linear_combination ((dirDeriv (1, 0) G (z, conj z) - dirDeriv (0, 1) G (z, conj z)) / 2) * I_mul_I

/-- `∂` of `l(z) = G(z, z̄)`. -/
theorem dz_diag (hG : Differentiable ℂ G) :
    dz (fun z ↦ G (z, conj z)) = fun z ↦ dirDeriv (1, 0) G (z, conj z) := by
  funext z
  rw [dz, fderiv_diag hG, fderiv_diag hG, fderiv_pair, fderiv_pair]
  simp only [map_one, conj_I]
  linear_combination ((dirDeriv (0, 1) G (z, conj z) - dirDeriv (1, 0) G (z, conj z)) / 2) * I_mul_I

/-- (1597-1601): `∂_z^j ∂̄_w^k L(z₀, z₀) = ∂^j ∂̄^k l(z₀)` for `L(z, w) = G(z, w̄)`, `G` entire, and
`l(z) = L(z, z)`; the paper takes `z₀ = 0`. -/
theorem dz_dbar_diag (hG : Differentiable ℂ G) (j k : ℕ) (z₀ : ℂ) :
    dz^[j] (fun z ↦ dbar^[k] (fun w ↦ G (z, conj w)) z₀) z₀ =
      dz^[j] (dbar^[k] fun z ↦ G (z, conj z)) z₀ := by
  have h1 (z : ℂ) (k : ℕ) : dbar^[k] (fun w ↦ G (z, conj w)) =
      fun w ↦ (dirDeriv (0, 1))^[k] G (z, conj w) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, dbar_snd (differentiable_dirDeriv_iterate _ hG k),
        Function.iterate_succ_apply']
  have h2 (k : ℕ) : dbar^[k] (fun z ↦ G (z, conj z)) =
      fun z ↦ (dirDeriv (0, 1))^[k] G (z, conj z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, dbar_diag (differentiable_dirDeriv_iterate _ hG k),
        Function.iterate_succ_apply']
  have hH := differentiable_dirDeriv_iterate (0, 1) hG k
  set H := (dirDeriv (0, 1))^[k] G
  have h3 (j : ℕ) : dz^[j] (fun z ↦ H (z, conj z₀)) =
      fun z ↦ (dirDeriv (1, 0))^[j] H (z, conj z₀) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, dz_fst (differentiable_dirDeriv_iterate _ hH j),
        Function.iterate_succ_apply']
  have h4 (j : ℕ) : dz^[j] (fun z ↦ H (z, conj z)) =
      fun z ↦ (dirDeriv (1, 0))^[j] H (z, conj z) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, dz_diag (differentiable_dirDeriv_iterate _ hH j),
        Function.iterate_succ_apply']
  simp only [h1, h2]
  exact (congrFun (h3 j) z₀).trans (congrFun (h4 j) z₀).symm

end AKMW.Assembly

end
