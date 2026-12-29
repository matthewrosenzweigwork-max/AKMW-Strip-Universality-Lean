module

public import AKMW.Lib.Processes.GibbsDet
public import AKMW.Defs.MN
public import AKMW.Defs.LN
public import AKMW.Defs.DetK
public import AKMW.Defs.ProcessLaw

/-!
# The `k`-point functions are determinants

In the holomorphic frame `e^{-H_N}`, the `k`-point function of the rescaled process is the
determinant of the kernel `√(M_N(z) M_N(v)) L_N(z, v)`, at every point, and the rescaled process is
determinantal with this kernel.
-/

open MeasureTheory Matrix Finset
open scoped ENNReal ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

variable {Q : ℂ → EReal} {N : ℕ} {w : ℂ → ℝ≥0∞} {P : Fin N → Polynomial ℂ} {a : ℂ} {s θ : ℝ}

/-- The functions `√(M_N) · pull P_j`. -/
def frameFun (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Fin N → Polynomial ℂ)
    (j : Fin N) (z : ℂ) : ℂ :=
  (Real.sqrt (MN Q w N a s θ z).toReal : ℂ) * pull Q N a s θ (P j) z

/-- The unimodular gauge factor between the holomorphic frame and the weighted one. -/
def frameGauge (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((HN Q N a s θ z).re - HN Q N a s θ z)

theorem norm_frameGauge (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) :
    ‖frameGauge Q N a s θ z‖ = 1 := by
  rw [frameGauge, Complex.norm_exp]
  simp

/-- The weighted kernel is the finite rank kernel of the functions `√(M_N) · pull P_j`. -/
theorem frame_kernel_eq (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (P : Fin N → Polynomial ℂ) (a : ℂ)
    (s θ : ℝ) (z v : ℂ) :
    (Real.sqrt ((MN Q w N a s θ z).toReal * (MN Q w N a s θ v).toReal) : ℂ) *
      LN Q N a s θ P z v = finiteRankKernel (frameFun Q w N a s θ P) z v := by
  rw [finiteRankKernel_def, LN, mul_sum, Real.sqrt_mul ENNReal.toReal_nonneg]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [frameFun, frameFun, Complex.star_def, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem frameFun_eq (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (P : Fin N → Polynomial ℂ) (a : ℂ)
    (s θ : ℝ) (j : Fin N) (z : ℂ) :
    frameFun Q w N a s θ P j z =
      s * frameGauge Q N a s θ z * orthoFun w P j (chart a s θ z) := by
  have h1 : Real.sqrt (MN Q w N a s θ z).toReal =
      Real.exp (HN Q N a s θ z).re * Real.sqrt (w (chart a s θ z)).toReal := by
    rw [MN, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.sqrt_mul (Real.exp_pos _).le, two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [frameFun, h1, pull, frameGauge, orthoFun, sub_eq_add_neg, Complex.exp_add]
  push_cast
  ring

/-- The gauge factor does not change determinants. -/
theorem det_frame (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (P : Fin N → Polynomial ℂ) (a : ℂ)
    (s θ : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    (Matrix.of fun i j ↦ finiteRankKernel (frameFun Q w N a s θ P) (z i) (z j)).det =
      ((s ^ (2 * k) : ℝ) : ℂ) *
        ((Matrix.of (finiteRankKernel (orthoFun w P))).submatrix (fun i ↦ chart a s θ (z i))
        (fun i ↦ chart a s θ (z i))).det := by
  set A := (Matrix.of (finiteRankKernel (orthoFun w P))).submatrix (fun i ↦ chart a s θ (z i))
        (fun i ↦ chart a s θ (z i)) with hA
  have h1 : (Matrix.of fun i j ↦ finiteRankKernel (frameFun Q w N a s θ P) (z i) (z j)) =
      Matrix.of fun i j ↦ (s * frameGauge Q N a s θ (z i)) *
        (Matrix.of fun i j ↦ (s * conj (frameGauge Q N a s θ (z j))) * A i j) i j := by
    ext i j
    simp only [of_apply, hA, submatrix_apply, finiteRankKernel_def, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [frameFun_eq, frameFun_eq]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  have h2 (i : Fin k) : (s * frameGauge Q N a s θ (z i)) * (s * conj (frameGauge Q N a s θ (z i))) =
      ((s ^ 2 : ℝ) : ℂ) := by
    have h3 : frameGauge Q N a s θ (z i) * conj (frameGauge Q N a s θ (z i)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_frameGauge]
      simp
    push_cast
    linear_combination (s : ℂ) ^ 2 * h3
  rw [h1, det_mul_column, det_mul_row, ← mul_assoc, ← prod_mul_distrib]
  simp_rw [h2]
  rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
  push_cast
  ring

theorem measurable_frameFun (hw : Measurable w) (Q : ℂ → EReal) (P : Fin N → Polynomial ℂ)
    (a : ℂ) (s θ : ℝ) (j : Fin N) : Measurable (frameFun Q w N a s θ P j) := by
  have h1 : frameFun Q w N a s θ P j =
      fun z ↦ s * frameGauge Q N a s θ z * orthoFun w P j (chart a s θ z) :=
    funext fun z ↦ frameFun_eq Q w P a s θ j z
  have h2 : Continuous (frameGauge Q N a s θ) := by
    unfold frameGauge HN
    fun_prop
  have h3 := (measurable_orthoFun hw P j).comp (Limit.continuous_chart a s θ).measurable
  rw [h1]
  exact (measurable_const.mul h2.measurable).mul h3

/-- N31 and O4: the `k`-point function is the determinant at every point. -/
theorem kPoint_eq_detK (hw : Measurable w) (hfin : ∀ z, w z ≠ ∞) (hP : IsOrthonormalPoly w N P)
    (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    kPoint w N a s θ k z = detK (fun z v ↦
      (Real.sqrt ((MN Q w N a s θ z).toReal * (MN Q w N a s θ v).toReal) : ℂ) *
        LN Q N a s θ P z v) k z := by
  rw [detK, kPoint_eq_finiteRankKernel hw hfin hP a hs θ k z]
  simp_rw [frame_kernel_eq]
  rw [det_frame, Complex.re_ofReal_mul]

/-- N31 and O4: the rescaled process is determinantal. -/
theorem isDeterminantal_processLaw (hw : Measurable w) (hfin : ∀ z, w z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    IsDeterminantal (processLaw w N a s θ) id (fun z v ↦
      (Real.sqrt ((MN Q w N a s θ z).toReal * (MN Q w N a s θ v).toReal) : ℂ) *
        LN Q N a s θ P z v) area where
  measurable := measurable_id
  measurable_kernel := by
    have h1 : (Function.uncurry fun z v ↦
        (Real.sqrt ((MN Q w N a s θ z).toReal * (MN Q w N a s θ v).toReal) : ℂ) *
          LN Q N a s θ P z v) =
        Function.uncurry (finiteRankKernel (frameFun Q w N a s θ P)) :=
      funext fun p ↦ frame_kernel_eq Q w P a s θ p.1 p.2
    rw [h1]
    exact measurable_finiteRankKernel fun j ↦ measurable_frameFun hw Q P a s θ j
  ae_det_nonneg n := by
    refine ae_of_all _ fun x ↦ ?_
    have h1 := (posSemidef_finiteRankKernel (frameFun Q w N a s θ P) x).det_nonneg
    simp_rw [← frame_kernel_eq] at h1
    exact h1
  lintegral_factorialCountMoment {m n} B c hB _ hd := by
    obtain ⟨h0, ht, -⟩ := partition_and_density hw hfin hP
    have hs' : MeasurableSet (Set.univ.pi fun p ↦ B (c p)) :=
      MeasurableSet.univ_pi fun p ↦ hB (c p)
    have hr : Measurable (rescaled a s θ : (Fin N → ℂ) → PointMeasure ℂ) := by
      unfold rescaled
      refine PointMeasure.measurable_ofTuple.comp (Measurable.of_eval fun j ↦ ?_)
      fun_prop
    simp only [id_eq]
    rw [processLaw, lintegral_map (PointMeasure.measurable_factorialCountMoment hB c) hr]
    have h1 (x : Fin N → ℂ) : (rescaled a s θ x).factorialCountMoment B c =
        ∑ e : Fin n ↪ Fin N, (Set.univ.pi fun p ↦ B (c p)).indicator (1 : (Fin n → ℂ) → ℝ≥0∞)
          (fun i ↦ Complex.exp (-(θ * Complex.I)) * (x (e i) - a) / s) :=
      PointMeasure.factorialCountMoment_ofTuple hB hd c _
    simp_rw [h1]
    rw [kPoint_density hw h0 ht a hs θ n (measurable_one.indicator hs'),
      ← lintegral_indicator hs']
    refine lintegral_congr fun y ↦ ?_
    rw [kPoint_eq_detK hw hfin hP Q a hs θ n y]
    by_cases hy : y ∈ Set.univ.pi fun p ↦ B (c p)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
      rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

end AKMW.Processes

end
