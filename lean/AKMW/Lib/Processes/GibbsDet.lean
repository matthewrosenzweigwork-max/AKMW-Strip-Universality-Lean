module

public import AKMW.Lib.Processes.Vandermonde
public import AKMW.Lib.Processes.GibbsMarginal
public import AKMW.Defs.IsOrthonormalPoly
public import TauCeti.Probability.Determinantal.Correlation
public import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The Gibbs measure is a determinantal ensemble

For orthonormal polynomials `P_j` of degree less than `N`, the Gibbs density is the density of the
determinantal ensemble of the functions `P_j √w`.
-/

open MeasureTheory Matrix Finset
open scoped ENNReal ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

variable {N : ℕ} {w : ℂ → ℝ≥0∞} {P : Fin N → Polynomial ℂ}

/-- The functions `P_j √w`. -/
def orthoFun (w : ℂ → ℝ≥0∞) (P : Fin N → Polynomial ℂ) (j : Fin N) (Z : ℂ) : ℂ :=
  (P j).eval Z * (Real.sqrt (w Z).toReal : ℂ)

theorem measurable_orthoFun (hw : Measurable w) (P : Fin N → Polynomial ℂ) (j : Fin N) :
    Measurable (orthoFun w P j) := by
  unfold orthoFun
  have := (P j).continuous.measurable
  fun_prop

theorem orthoFun_mul_star (w : ℂ → ℝ≥0∞) (P : Fin N → Polynomial ℂ) (i j : Fin N) (Z : ℂ) :
    orthoFun w P i Z * star (orthoFun w P j Z) =
      (P i).eval Z * conj ((P j).eval Z) * ((w Z).toReal : ℂ) := by
  have h : ((Real.sqrt (w Z).toReal : ℝ) : ℂ) * (Real.sqrt (w Z).toReal : ℝ) =
      ((w Z).toReal : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  rw [orthoFun, orthoFun, Complex.star_def, map_mul, Complex.conj_ofReal, ← h]
  ring

theorem integral_orthoFun (hP : IsOrthonormalPoly w N P) (i j : Fin N) :
    ∫ Z, orthoFun w P i Z * star (orthoFun w P j Z) ∂area = if i = j then 1 else 0 := by
  simp_rw [orthoFun_mul_star]
  exact hP.2 i j

theorem memLp_orthoFun (hw : Measurable w) (hP : IsOrthonormalPoly w N P) (j : Fin N) :
    MemLp (orthoFun w P j) 2 area := by
  have hm := (measurable_orthoFun hw P j).aestronglyMeasurable (μ := area)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 : Integrable (fun Z ↦ orthoFun w P j Z * star (orthoFun w P j Z)) area := by
    by_contra h
    have h2 := integral_orthoFun hP j j
    rw [integral_undef h] at h2
    simp at h2
  refine h1.norm.congr (ae_of_all _ fun Z ↦ ?_)
  simp [sq]

/-- The Gibbs density is a constant multiple of the determinantal density. -/
theorem exists_const_mul_gibbsDensity (hfin : ∀ Z, w Z ≠ ∞) (hP : IsOrthonormalPoly w N P) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ x : Fin N → ℂ,
      ENNReal.ofReal (determinantalDensity (orthoFun w P) x) = c * gibbsDensity w x := by
  refine ⟨ENNReal.ofReal (‖(Matrix.of fun i m : Fin N ↦ (P i).coeff m).det‖ ^ 2) /
    (N.factorial : ℝ≥0∞), ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (by exact_mod_cast N.factorial_ne_zero), fun x ↦ ?_⟩
  have h1 : (Matrix.of fun i j ↦ orthoFun w P i (x j)).det =
      (∏ j, (Real.sqrt (w (x j)).toReal : ℂ)) * (Matrix.of fun i j ↦ (P i).eval (x j)).det := by
    rw [← det_mul_row]
    congr 1
    ext i j
    simp only [of_apply, orthoFun]
    ring
  have h2 : ENNReal.ofReal (‖∏ j, (Real.sqrt (w (x j)).toReal : ℂ)‖ ^ 2) = ∏ j, w (x j) := by
    rw [norm_prod, ← prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin _)]
  rw [determinantalDensity_def, Fintype.card_fin,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast N.factorial_pos), ENNReal.ofReal_natCast, h1,
    norm_mul, mul_pow, ENNReal.ofReal_mul (by positivity), h2, ofReal_norm_det_eval_sq P hP.1,
    gibbsDensity, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-- With orthonormal polynomials the partition function is positive and finite, and the
normalized Gibbs density is the determinantal density. -/
theorem partition_and_density (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) :
    partition w N ≠ 0 ∧ partition w N ≠ ∞ ∧ ∀ x : Fin N → ℂ,
      (partition w N)⁻¹ * gibbsDensity w x =
        ENNReal.ofReal (determinantalDensity (orthoFun w P) x) := by
  obtain ⟨c, hc, h⟩ := exists_const_mul_gibbsDensity hfin hP
  have hprob := isProbabilityMeasure_determinantalEnsemble (memLp_orthoFun hw hP)
    (integral_orthoFun hP)
  have h1 : c * partition w N = 1 := by
    rw [partition, ← lintegral_const_mul _ (measurable_gibbsDensity hw)]
    simp_rw [← h]
    have := hprob.measure_univ
    rwa [determinantalEnsemble_apply MeasurableSet.univ, Measure.restrict_univ] at this
  have h0 : partition w N ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have ht : partition w N ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.mul_top hc0] at h1
    exact ENNReal.top_ne_one h1
  refine ⟨h0, ht, fun x ↦ ?_⟩
  rw [h, ← ENNReal.eq_inv_of_mul_eq_one_left h1]

/-- The Gibbs measure with orthonormal polynomials is a determinantal ensemble. -/
theorem gibbs_eq_determinantalEnsemble (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) :
    gibbs w N = determinantalEnsemble area (orthoFun w P) := by
  rw [gibbs, determinantalEnsemble_def,
    ← withDensity_smul _ (measurable_gibbsDensity hw)]
  congr 1
  funext x
  exact (partition_and_density hw hfin hP).2.2 x

/-- `kPoint` is `s^{2k}` times the kernel determinant of the functions `P_j √w` at the chart
points. -/
theorem kPoint_eq_finiteRankKernel (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) (k : ℕ)
    (z : Fin k → ℂ) :
    kPoint w N a s θ k z = s ^ (2 * k) *
      ((Matrix.of (finiteRankKernel (orthoFun w P))).submatrix (fun i ↦ chart a s θ (z i))
        (fun i ↦ chart a s θ (z i))).det.re := by
  set u : Fin k → ℂ := fun i ↦ chart a s θ (z i) with hu
  set d := ((Matrix.of (finiteRankKernel (orthoFun w P))).submatrix u u).det with hd
  obtain ⟨h0, ht, hdens⟩ := partition_and_density hw hfin hP
  rw [kPoint]
  by_cases hk : k ≤ N
  · have hsum : k + (N - k) = N := Nat.add_sub_cancel' hk
    let σ : Fin N ≃ Fin k ⊕ Fin (N - k) := (finCongr hsum.symm).trans finSumFinEquiv.symm
    have hpt (y : Fin (N - k) → ℂ) : (partition w N)⁻¹ * gibbsDensity w (Sum.elim u y) =
        (N.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (RCLike.re
          ((Matrix.of (finiteRankKernel (orthoFun w P))).submatrix (Fin.append u y)
            (Fin.append u y)).det) := by
      have h1 : Sum.elim u y ∘ σ = Fin.append u y ∘ finCongr hsum.symm := by
        have h2 : Sum.elim u y = Fin.append u y ∘ finSumFinEquiv := by
          ext s
          cases s <;> simp
        rw [h2]
        funext i
        simp [σ]
      rw [← gibbsDensity_comp_equiv w σ, h1, hdens, determinantalDensity_comp_equiv,
        Fintype.card_fin, ENNReal.ofReal_div_of_pos (by exact_mod_cast N.factorial_pos),
        ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    have hint : (partition w N)⁻¹ * ∫⁻ y : Fin (N - k) → ℂ, gibbsDensity w (Sum.elim u y)
        ∂(Measure.pi fun _ ↦ area) =
        (N.factorial : ℝ≥0∞)⁻¹ * ((N - k).factorial * ENNReal.ofReal d.re) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0)]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast N.factorial_ne_zero)),
        lintegral_ofReal_re_det_submatrix_finiteRankKernel_append (memLp_orthoFun hw hP)
          (integral_orthoFun hP) u (N - k), Fintype.card_fin, Nat.descFactorial_self]
      rfl
    have hd0 : 0 ≤ d.re :=
      (posSemidef_finiteRankKernel (orthoFun w P) u).re_det_nonneg
    have hn : (N.factorial : ℝ≥0∞) * (N.factorial : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast N.factorial_ne_zero) (ENNReal.natCast_ne_top _)
    rw [mul_assoc, hint]
    have h3 : (N.descFactorial k : ℝ≥0∞) * ENNReal.ofReal (s ^ (2 * k)) *
        ((N.factorial : ℝ≥0∞)⁻¹ * ((N - k).factorial * ENNReal.ofReal d.re)) =
        ENNReal.ofReal (s ^ (2 * k) * d.re) := by
      calc _ = (((N - k).factorial * N.descFactorial k : ℕ) * (N.factorial : ℝ≥0∞)⁻¹) *
            (ENNReal.ofReal (s ^ (2 * k)) * ENNReal.ofReal d.re) := by push_cast; ring
        _ = _ := by
            rw [Nat.factorial_mul_descFactorial hk, hn, one_mul,
              ENNReal.ofReal_mul (by positivity)]
    rw [h3, ENNReal.toReal_ofReal (by positivity)]
  · have h1 : d = 0 := det_finiteRankKernel_eq_zero_of_card_lt _ (by simpa using hk) _
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hk), h1]
    simp

end AKMW.Processes

end
