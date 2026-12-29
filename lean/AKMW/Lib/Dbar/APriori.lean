module

public import AKMW.Lib.Dbar.Wirtinger

/-!
# The weighted identity for smooth weights (1398-1405)

For smooth `Φ` and test functions,
`∫ |∂̄φ|² e^Φ = ∫ |∂φ + φ ∂Φ|² e^Φ + (1/4) ∫ |φ|² Δ₀Φ e^Φ`.
With `φ = conj(v) e^{-Φ}` this is the printed identity for the formal adjoint
`D_Φ = -∂ + ∂Φ` of `∂̄` in `L²(e^{-Φ})`.
-/

open MeasureTheory Filter Topology Set Complex InnerProductSpace
open scoped ComplexConjugate

public section

namespace AKMW.Dbar

variable {P : ℂ → ℝ} {φ v : ℂ → ℂ}

theorem laplacian_ofReal (hP : ContDiff ℝ 2 P) (z : ℂ) :
    (Laplacian.laplacian (fun w ↦ (P w : ℂ)) : ℂ → ℂ) z =
      ((Laplacian.laplacian P : ℂ → ℝ) z : ℂ) :=
  hP.contDiffAt.laplacian_CLM_comp_left (l := ofRealCLM)

theorem contDiff_ofReal {n : WithTop ℕ∞} (hP : ContDiff ℝ n P) :
    ContDiff ℝ n fun w ↦ (P w : ℂ) := ofRealCLM.contDiff.comp hP

theorem contDiff_conj {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n fun w ↦ conj (φ w) := conjCLE.contDiff.comp hφ

theorem continuous_laplacian_real (hP : ContDiff ℝ 2 P) :
    Continuous (Laplacian.laplacian P : ℂ → ℝ) := by
  have h : ContDiff ℝ 0 (dbar (dz fun w ↦ (P w : ℂ))) :=
    contDiff_dbar (n := 1) (contDiff_dz (contDiff_ofReal hP) (by norm_num)) (by norm_num)
  have e : (Laplacian.laplacian P : ℂ → ℝ) = fun z ↦ (4 * dbar (dz fun w ↦ (P w : ℂ)) z).re := by
    ext z
    rw [dbar_dz (contDiff_ofReal hP), laplacian_ofReal hP, mul_div_cancel₀ _ (by norm_num),
      ofReal_re]
  rw [e]
  exact continuous_re.comp (continuous_const.mul h.continuous)

/-- The two integrations by parts, in complex form. -/
theorem integral_dbar_mul_conj_mul_exp (hP : ContDiff ℝ 2 P) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ z, dbar φ z * conj (dbar φ z) * Real.exp (P z) =
      ∫ z, ((dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z) *
        conj (dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z) * Real.exp (P z) +
        φ z * conj (φ z) * ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ) * Real.exp (P z)) := by
  set p : ℂ → ℂ := fun w ↦ (P w : ℂ) with hp
  set E : ℂ → ℂ := fun w ↦ (Real.exp (P w) : ℂ) with hE
  have hpd : ContDiff ℝ 2 p := contDiff_ofReal hP
  have hEd : ContDiff ℝ 2 E := contDiff_ofReal hP.exp
  have hφb : ContDiff ℝ 1 (dbar φ) := contDiff_dbar hφ (by norm_num)
  have hφz : ContDiff ℝ 1 (dz φ) := contDiff_dz hφ (by norm_num)
  have hpz : ContDiff ℝ 1 (dz p) := contDiff_dz hpd (by norm_num)
  have hφc : ContDiff ℝ 2 fun w ↦ conj (φ w) := contDiff_conj hφ
  have two : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have dφ := hφ.differentiable two_ne_zero
  have dP := hP.differentiable two_ne_zero
  have dE := hEd.differentiable two_ne_zero
  have dφc := hφc.differentiable two_ne_zero
  have dφb := hφb.differentiable one_ne_zero
  have dφz := hφz.differentiable one_ne_zero
  have dpz := hpz.differentiable one_ne_zero
  have hcc : HasCompactSupport fun w ↦ conj (φ w) := hc.comp_left (g := fun x : ℂ ↦ conj x) (by simp)
  have eE : ∀ z, dz E z = E z * dz p z := fun z ↦ dz_exp (dP z)
  have eE' : ∀ z, dbar E z = E z * dbar p z := fun z ↦ dbar_exp (dP z)
  -- first integration by parts
  have h1 : ∫ z, dbar φ z * conj (dbar φ z) * E z =
      -∫ z, conj (φ z) * (E z * dz p z * dbar φ z +
        E z * ((Laplacian.laplacian φ : ℂ → ℂ) z / 4)) := by
    have h := integral_mul_dz (f := fun w ↦ conj (φ w)) (g := fun w ↦ E w * dbar φ w)
      (hφc.of_le two) ((hEd.of_le two).mul hφb) hcc
    rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero, eq_comm]
    calc _ = -∫ z, conj (φ z) * dz (fun w ↦ E w * dbar φ w) z := by
          congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
          change _ = conj (φ z) * dz (fun w ↦ E w * dbar φ w) z
          rw [dz_mul (dE z) (dφb z), eE, dz_dbar hφ]
      _ = ∫ z, dz (fun w ↦ conj (φ w)) z * (E z * dbar φ z) := by rw [h, neg_neg]
      _ = _ := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [dz_conj (dφ z)]; ring
  -- second integration by parts
  set G : ℂ → ℂ := fun z ↦ dz φ z + φ z * dz p z with hG
  have hGd : ContDiff ℝ 1 G := hφz.add ((hφ.of_le two).mul hpz)
  have hGc : HasCompactSupport G := (hasCompactSupport_dz hc).add hc.mul_right
  have h2 : ∫ z, G z * conj (G z) * E z =
      -∫ z, conj (φ z) * (E z * dz p z * dbar φ z +
        E z * ((Laplacian.laplacian φ : ℂ → ℂ) z / 4) +
        E z * φ z * ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ)) := by
    have h := integral_mul_dbar (f := G) (g := fun w ↦ conj (φ w) * E w) hGd
      ((hφc.mul hEd).of_le two) hGc
    calc _ = ∫ z, G z * dbar (fun w ↦ conj (φ w) * E w) z := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          change _ = G z * dbar (fun w ↦ conj (φ w) * E w) z
          rw [dbar_mul (dφc z) (dE z), eE', dbar_conj (dφ z), ← conj_dz_ofReal P z (dP z)]
          simp only [hG, map_add, map_mul]
          ring
      _ = -∫ z, dbar G z * (conj (φ z) * E z) := h
      _ = _ := by
          congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have : dbar G z = (Laplacian.laplacian φ : ℂ → ℂ) z / 4 + (dbar φ z * dz p z +
              φ z * ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ)) := by
            rw [hG, dbar_add (g := fun w ↦ φ w * dz p w) (dφz z) ((dφ z).mul (dpz z)),
              dbar_mul (dφ z) (dpz z), dbar_dz hφ, dbar_dz hpd, hp, laplacian_ofReal hP]
          simp only [this]; ring
  have cE : Continuous E := hEd.continuous
  have cL : Continuous fun z ↦ ((Laplacian.laplacian P : ℂ → ℝ) z : ℂ) :=
    continuous_ofReal.comp (continuous_laplacian_real hP)
  have cLφ : Continuous (Laplacian.laplacian φ : ℂ → ℂ) := by
    have h : ContDiff ℝ 0 (dbar (dz φ)) := contDiff_dbar hφz (by norm_num)
    have e : (Laplacian.laplacian φ : ℂ → ℂ) = fun z ↦ 4 * dbar (dz φ) z := by
      ext z; rw [dbar_dz hφ, mul_div_cancel₀ _ (by norm_num)]
    rw [e]; exact continuous_const.mul h.continuous
  have i1 : Integrable fun z ↦ G z * conj (G z) * E z :=
    ((hGd.continuous.mul (continuous_conj.comp hGd.continuous)).mul cE).integrable_of_hasCompactSupport
      hGc.mul_right.mul_right
  have i2 : Integrable fun z ↦ φ z * conj (φ z) *
      ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ) * E z :=
    (((hφ.continuous.mul hφc.continuous).mul (cL.div_const 4)).mul cE).integrable_of_hasCompactSupport
      hc.mul_right.mul_right.mul_right
  have i3 : Integrable fun z ↦ conj (φ z) * (E z * dz p z * dbar φ z +
      E z * ((Laplacian.laplacian φ : ℂ → ℂ) z / 4)) :=
    (hφc.continuous.mul (((cE.mul hpz.continuous).mul hφb.continuous).add
      (cE.mul (cLφ.div_const 4)))).integrable_of_hasCompactSupport hcc.mul_right
  have h3 : ∫ z, φ z * conj (φ z) * ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ) * E z =
      (∫ z, conj (φ z) * (E z * dz p z * dbar φ z +
        E z * ((Laplacian.laplacian φ : ℂ → ℂ) z / 4) +
        E z * φ z * ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ))) -
      ∫ z, conj (φ z) * (E z * dz p z * dbar φ z +
        E z * ((Laplacian.laplacian φ : ℂ → ℂ) z / 4)) := by
    rw [← integral_sub _ i3]
    · exact integral_congr_ae (.of_forall fun z ↦ by ring)
    · refine (i3.add i2).congr (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply]; ring
  rw [integral_add i1 i2, h1, h2, h3]
  ring

/-- `∫ |∂̄φ|² e^Φ = ∫ |∂φ + φ ∂Φ|² e^Φ + (1/4) ∫ |φ|² Δ₀Φ e^Φ` for smooth `Φ`. -/
theorem integral_normSq_dbar_mul_exp (hP : ContDiff ℝ 2 P) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ z, ‖dbar φ z‖ ^ 2 * Real.exp (P z) =
      (∫ z, ‖dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z‖ ^ 2 * Real.exp (P z)) +
        4⁻¹ * ∫ z, ‖φ z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (P z) := by
  have h := integral_dbar_mul_conj_mul_exp hP hφ hc
  have hG : Continuous fun z ↦ dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z :=
    (contDiff_dz (m := 1) hφ (by norm_num)).continuous.add
      (hφ.continuous.mul (contDiff_dz (m := 1) (contDiff_ofReal hP) (by norm_num)).continuous)
  have hGc : HasCompactSupport fun z ↦ dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z :=
    (hasCompactSupport_dz hc).add hc.mul_right
  have cE : Continuous fun z ↦ Real.exp (P z) := Real.continuous_exp.comp hP.continuous
  have hsq : ∀ {u : ℂ → ℂ}, HasCompactSupport u → HasCompactSupport fun z ↦ ‖u z‖ ^ 2 :=
    fun {u} hu ↦ hu.mono fun z hz hz' ↦ hz (by simp [hz'])
  have i1 : Integrable fun z ↦ ‖dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z‖ ^ 2 * Real.exp (P z) :=
    ((hG.norm.pow 2).mul cE).integrable_of_hasCompactSupport (hsq hGc).mul_right
  have i2 : Integrable fun z ↦ ‖φ z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (P z) :=
    (((hφ.continuous.norm.pow 2).mul (continuous_laplacian_real hP)).mul
      cE).integrable_of_hasCompactSupport (hsq hc).mul_right.mul_right
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  have e1 : ∀ (x : ℂ) (r : ℝ), ((‖x‖ ^ 2 * r : ℝ) : ℂ) = x * conj x * (r : ℂ) := fun x r ↦ by
    rw [mul_conj, normSq_eq_norm_sq, ofReal_mul]
  apply ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine (integral_congr_ae (.of_forall fun z ↦ e1 _ _)).trans (h.trans ?_)
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have e2 : (((‖φ z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (P z) : ℝ)) : ℂ) =
      φ z * conj (φ z) * ((Laplacian.laplacian P : ℂ → ℝ) z : ℂ) * (Real.exp (P z) : ℂ) := by
    rw [mul_assoc, e1, ofReal_mul]; ring
  simp only [ofReal_add, e1, ofReal_mul (4⁻¹ : ℝ), e2, ofReal_inv, ofReal_ofNat]
  ring

/-- The formal adjoint `D_Φ = -∂ + ∂Φ` of `∂̄` in `L²(e^{-Φ})` (1398). -/
@[expose] noncomputable def adj (P : ℂ → ℝ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dz v z + dz (fun w ↦ (P w : ℂ)) z * v z

/-- `∂̄(conj(v) e^{-Φ}) = -conj(D_Φ v) e^{-Φ}`. -/
theorem dbar_conj_mul_exp_neg (hP : ContDiff ℝ 2 P) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    dbar (fun w ↦ conj (v w) * (Real.exp (-P w) : ℂ)) z =
      -conj (adj P v z) * Real.exp (-P z) := by
  have dP := hP.differentiable two_ne_zero z
  have dv := hv.differentiable two_ne_zero z
  have dn : DifferentiableAt ℝ (fun w ↦ -P w) z := dP.neg
  have dp : DifferentiableAt ℝ (fun w ↦ (P w : ℂ)) z := ofRealCLM.differentiableAt.comp z dP
  have e : dbar (fun w ↦ ((-P w : ℝ) : ℂ)) z = -dbar (fun w ↦ (P w : ℂ)) z := by
    have := dbar_const_mul (-1) dp
    simpa using this
  rw [dbar_mul ((contDiff_conj hv).differentiable two_ne_zero z)
    ((contDiff_ofReal hP.neg.exp).differentiable two_ne_zero z), dbar_conj dv,
    dbar_exp dn, e, adj, map_add, map_neg, map_mul, conj_dz_ofReal P z dP]
  ring

/-- (1401-1405): `‖D_Φ v‖² = ‖∂̄v‖² + (1/4) ∫ |v|² Δ₀Φ e^{-Φ}` for `v ∈ C_c^∞`. -/
theorem integral_normSq_adj (hP : ContDiff ℝ 2 P) (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) :
    ∫ z, ‖adj P v z‖ ^ 2 * Real.exp (-P z) =
      (∫ z, ‖dbar v z‖ ^ 2 * Real.exp (-P z)) +
        4⁻¹ * ∫ z, ‖v z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (-P z) := by
  have hcc : HasCompactSupport fun w ↦ conj (v w) :=
    hc.comp_left (g := fun x : ℂ ↦ conj x) (by simp)
  have h := integral_normSq_dbar_mul_exp hP
    (φ := fun w ↦ conj (v w) * (Real.exp (-P w) : ℂ))
    ((contDiff_conj hv).mul (contDiff_ofReal hP.neg.exp)) hcc.mul_right
  have hx : ∀ x : ℝ, Real.exp (-x) ^ 2 * Real.exp x = Real.exp (-x) := fun x ↦ by
    rw [sq, mul_assoc, ← Real.exp_add]; simp
  have en : ∀ z, ‖(Real.exp (-P z) : ℂ)‖ = Real.exp (-P z) := fun z ↦ by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have key : ∀ z, dz (fun w ↦ conj (v w) * (Real.exp (-P w) : ℂ)) z +
      conj (v z) * (Real.exp (-P z) : ℂ) * dz (fun w ↦ (P w : ℂ)) z =
      conj (dbar v z) * Real.exp (-P z) := fun z ↦ by
    have dP := hP.differentiable two_ne_zero z
    have dn : DifferentiableAt ℝ (fun w ↦ -P w) z := dP.neg
    have dp : DifferentiableAt ℝ (fun w ↦ (P w : ℂ)) z := ofRealCLM.differentiableAt.comp z dP
    have e : dz (fun w ↦ ((-P w : ℝ) : ℂ)) z = -dz (fun w ↦ (P w : ℂ)) z := by
      have hh := conj_dz_ofReal (fun w ↦ -P w) z dn
      have h2 := conj_dz_ofReal P z dP
      have := dbar_const_mul (-1) dp
      have h3 : dbar (fun w ↦ ((-P w : ℝ) : ℂ)) z = -dbar (fun w ↦ (P w : ℂ)) z := by
        simpa using this
      apply (starRingEnd ℂ).injective
      rw [hh, h3, map_neg, h2]
    rw [dz_mul ((contDiff_conj hv).differentiable two_ne_zero z)
      ((contDiff_ofReal hP.neg.exp).differentiable two_ne_zero z),
      dz_conj (hv.differentiable two_ne_zero z), dz_exp dn, e]
    ring
  simp only [dbar_conj_mul_exp_neg hP hv, key, norm_mul, norm_neg, RCLike.norm_conj, en, mul_pow] at h
  have r1 : ∀ x y : ℝ, x * Real.exp (-y) ^ 2 * Real.exp y = x * Real.exp (-y) := fun x y ↦ by
    rw [mul_assoc, hx]
  have r2 : ∀ x l y : ℝ, x * Real.exp (-y) ^ 2 * l * Real.exp y = x * l * Real.exp (-y) :=
    fun x l y ↦ by
      linear_combination (x * l) * hx y
  simpa only [r1, r2] using h

end AKMW.Dbar

end
