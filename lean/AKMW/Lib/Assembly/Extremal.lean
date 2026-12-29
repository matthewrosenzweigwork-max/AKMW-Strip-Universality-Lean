module

public import AKMW.Lib.Processes.FrameBasis
public import AKMW.Lib.Growth.Along
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The extremal characterization of `L^{(N)}(z, z)` (paper 1355-1360)

`L^{(N)}(z, z)` is the largest value of `|h(z)|²` for `h` in the unit ball of `𝒫_N`, and it is
attained.
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes

variable {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]} {Q : ℂ → EReal} {a : ℂ} {s θ : ℝ}

/-- `L^{(N)}(z, z)` as a real number. -/
@[expose] noncomputable def diagN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Fin N → ℂ[X])
    (z : ℂ) : ℝ := ∑ j, ‖pull Q N a s θ (P j) z‖ ^ 2

theorem LN_self (z : ℂ) : LN Q N a s θ P z z = (diagN Q N a s θ P z : ℂ) := by
  rw [LN, diagN, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem diagN_nonneg (z : ℂ) : 0 ≤ diagN Q N a s θ P z :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Cauchy-Schwarz (1594). -/
theorem norm_LN_le (z v : ℂ) :
    ‖LN Q N a s θ P z v‖ ≤ Real.sqrt (diagN Q N a s θ P z) * Real.sqrt (diagN Q N a s θ P v) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem pull_sum (c : Fin N → ℂ) (z : ℂ) :
    pull Q N a s θ (∑ j, c j • P j) z = ∑ j, c j * pull Q N a s θ (P j) z := by
  simp only [pull, eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem degree_sum_smul_lt (hP : ∀ j, (P j).degree < N) (c : Fin N → ℂ) :
    (∑ j, c j • P j).degree < N :=
  mem_degreeLT.1 (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_degreeLT.2 (hP j)))

/-- Parseval's identity in the polynomials of degree `< N`. -/
theorem lintegral_sum_smul (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (c : Fin N → ℂ) :
    ∫⁻ Z, ‖(∑ j, c j • P j).eval Z‖ₑ ^ 2 * w Z ∂area = ENNReal.ofReal (∑ j, ‖c j‖ ^ 2) := by
  set F : ℂ → ℂ := fun Z ↦ ∑ j, c j * orthoFun w P j Z with hF
  have hL := fun j ↦ memLp_orthoFun hw hP j
  have hFL : MemLp F 2 area := memLp_finsetSum _ fun j _ ↦ (hL j).const_mul (c j)
  have hFm : AEStronglyMeasurable F area := (Finset.measurable_sum _ fun j _ ↦
    (measurable_orthoFun hw P j).const_mul (c j)).aestronglyMeasurable
  have h1 (Z : ℂ) : ‖(∑ j, c j • P j).eval Z‖ₑ ^ 2 * w Z = ENNReal.ofReal (‖F Z‖ ^ 2) := by
    have h2 : F Z = (∑ j, c j • P j).eval Z * (Real.sqrt (w Z).toReal : ℂ) := by
      simp only [hF, orthoFun, eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (hfin Z), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hFm).1 hFL) (ae_of_all _ fun _ ↦ by positivity)]
  congr 1
  have h3 (i j : Fin N) : Integrable
      (fun Z ↦ c i * conj (c j) * (orthoFun w P i Z * star (orthoFun w P j Z))) area :=
    ((hL i).integrable_mul (hL j).star).const_mul _
  have h4 (Z : ℂ) : ((‖F Z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * conj (c j) * (orthoFun w P i Z * star (orthoFun w P j Z)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hF]
    simp only [map_sum, Finset.sum_mul_sum, map_mul, Complex.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h5 : ((∫ Z, ‖F Z‖ ^ 2 ∂area : ℝ) : ℂ) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [h4]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h3 i j]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ h3 i j]
    simp_rw [integral_const_mul, integral_orthoFun hP]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h5

/-- Every polynomial of degree `< N` is a combination of an orthonormal basis. -/
theorem exists_eq_sum (hw : Measurable w) (hP : IsOrthonormalPoly w N P) {p : ℂ[X]}
    (hp : p.degree < N) : ∃ c : Fin N → ℂ, p = ∑ j, c j • P j := by
  have h1 : p ∈ Submodule.span ℂ (range P) := by
    rw [span_of_isOrthonormalPoly hw hP]; exact mem_degreeLT.2 hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
  exact ⟨c, hc.symm⟩

/-- `|h(z)|² ≤ L^{(N)}(z, z) ‖h‖²` for `h ∈ 𝒫_N` (1355-1360). -/
theorem enorm_pull_sq_le (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞) (hP : IsOrthonormalPoly w N P)
    {p : ℂ[X]} (hp : p.degree < N) (z : ℂ) :
    ‖pull Q N a s θ p z‖ₑ ^ 2 ≤
      ENNReal.ofReal (diagN Q N a s θ P z) * ∫⁻ Z, ‖p.eval Z‖ₑ ^ 2 * w Z ∂area := by
  obtain ⟨c, rfl⟩ := exists_eq_sum hw hP hp
  rw [lintegral_sum_smul hw hfin hP, ← ENNReal.ofReal_mul (diagN_nonneg z), pull_sum,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖∑ j, c j * pull Q N a s θ (P j) z‖ ≤ ∑ j, ‖c j‖ * ‖pull Q N a s θ (P j) z‖ :=
    (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  calc _ ≤ (∑ j, ‖c j‖ * ‖pull Q N a s θ (P j) z‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖c j‖ ^ 2) * ∑ j, ‖pull Q N a s θ (P j) z‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [mul_comm]; rfl

/-- The supremum in (1358-1360) is attained. -/
theorem exists_extremal (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞) (hP : IsOrthonormalPoly w N P)
    (z : ℂ) : ∃ p : ℂ[X], p.degree < N ∧ ∫⁻ Z, ‖p.eval Z‖ₑ ^ 2 * w Z ∂area ≤ 1 ∧
      ‖pull Q N a s θ p z‖ ^ 2 = diagN Q N a s θ P z := by
  set L := diagN Q N a s θ P z with hL
  have hL0 : 0 ≤ L := diagN_nonneg z
  set c : Fin N → ℂ := fun j ↦ ((Real.sqrt L)⁻¹ : ℝ) * conj (pull Q N a s θ (P j) z) with hc
  refine ⟨∑ j, c j • P j, degree_sum_smul_lt hP.1 c, ?_, ?_⟩
  · rw [lintegral_sum_smul hw hfin hP]
    refine ENNReal.ofReal_le_one.2 ?_
    have h1 : ∑ j, ‖c j‖ ^ 2 = L⁻¹ * L := by
      simp only [hc, norm_mul, RCLike.norm_conj, mul_pow, Complex.norm_real, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hL0]
      rw [← Finset.mul_sum]; rfl
    rw [h1]
    exact inv_mul_le_one
  · have h2 : ∑ j, c j * pull Q N a s θ (P j) z = (((Real.sqrt L)⁻¹ * L : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← LN_self, LN, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hc]; ring
    rw [pull_sum, h2, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt hL0]
    rcases hL0.eq_or_lt with h | h
    · rw [← h]; simp
    · field_simp

/-- `L^{(N)}(z, v̄)` is entire on `ℂ²`. -/
theorem differentiable_LN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Fin N → ℂ[X]) :
    Differentiable ℂ fun x : ℂ × ℂ ↦ LN Q N a s θ P x.1 (conj x.2) := by
  unfold LN
  refine Differentiable.fun_sum fun j _ ↦ ?_
  have h1 := Growth.differentiable_pull (Q := Q) N a s θ (P j)
  have h2 : Differentiable ℂ fun v : ℂ ↦ conj (pull Q N a s θ (P j) (conj v)) := fun v ↦ by
    have h3 := (h1 (conj v)).conj_conj
    rw [Complex.conj_conj] at h3
    exact h3
  exact (h1.comp differentiable_fst).mul (h2.comp differentiable_snd)

end AKMW.Assembly

end
