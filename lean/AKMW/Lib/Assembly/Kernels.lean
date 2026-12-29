module

public import AKMW.Lib.Assembly.Polarize
public import AKMW.Lib.Assembly.Lower

/-!
# Convergence of the reproducing kernels (paper 1548-1604)

The upper and the lower bound give convergence on the diagonal; polarization and Montel's theorem
give locally uniform convergence on `ℂ²`. Everything is along particle numbers `n j → ∞`.
`lem:approx` enters as the hypothesis `happ`.
-/

open MeasureTheory Filter Topology Set Metric Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {n : ℕ → ℕ} {lam : ℕ → ℝ≥0∞}
  {lamInf : ℝ≥0∞} {a : ℕ → ℂ} {θ : ℕ → ℝ} {S : Set ℝ} {P : ∀ j, Fin (n j) → ℂ[X]}

/-- Existence of the orthonormal bases (1613-1614). -/
theorem exists_isOrthonormalPoly_weight {N : ℕ} {l : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hloc : FreeSetting Q σ D ∨ l = ⊤)
    (hl : l ≠ 0) (hN : 1 ≤ N) : ∃ P, IsOrthonormalPoly (weight Q σ D N l) N P :=
  exists_isOrthonormalPoly (measurable_weight hset hloc hN hl) (weight_ne_top hset hloc hN hl)
    (Processes.partition_finite hset hl hloc hN).1

/-- Convergence on the diagonal (1548-1590). -/
theorem KernelSeq.tendsto_diagN (H : KernelSeq Q σ D p n lam lamInf a θ S P)
    (happ : ∀ (χ : ℝ → ℂ → ℝ) (Cχ : ℝ), (∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R) →
      ApproxAlong Q σ D p n lam a θ S χ) (z : ℂ) :
    Tendsto (fun j ↦ LN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z z) atTop
      (𝓝 (Lker S lamInf z z)) := by
  obtain ⟨χ, Cχ, hχ⟩ := exists_cutoffs
  have h1 := tendsto_of_le_liminf_of_limsup_le (H.le_liminf_diagN hχ (happ χ Cχ hχ) z)
    (H.limsup_diagN_le z)
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  obtain ⟨h3, h4, -⟩ := Lker_self H.hS lamInf z
  rw [ENNReal.toReal_ofReal h4] at h2
  rw [h3]
  refine ((Complex.continuous_ofReal.tendsto _).comp h2).congr fun j ↦ ?_
  simp only [Function.comp_apply]
  rw [LN_self, ENNReal.toReal_ofReal (diagN_nonneg z)]

/-- (eq:analyticconv), 1591-1604: `L^{(N)}(z, w) → L_λ(z, w)` locally uniformly on `ℂ²`. -/
theorem KernelSeq.tendsto_LN (H : KernelSeq Q σ D p n lam lamInf a θ S P)
    (happ : ∀ (χ : ℝ → ℂ → ℝ) (Cχ : ℝ), (∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R) →
      ApproxAlong Q σ D p n lam a θ S χ) :
    TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦
        LN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) x.1 x.2)
      (fun x ↦ Lker S lamInf x.1 x.2) atTop := by
  have h1 : TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦
        LN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) x.1 (conj x.2))
      (fun x ↦ Lker S lamInf x.1 (conj x.2)) atTop := by
    refine tendstoLocallyUniformly_of_diag (fun j ↦ differentiable_LN _ _ _ _ _ _)
      (differentiable_Lker H.hS lamInf) (fun K hK ↦ ?_) fun z ↦ ?_
    · obtain ⟨C, hC, h2⟩ := H.exists_diagN_le ((hK.image continuous_fst).union
        (hK.image (Complex.continuous_conj.comp continuous_snd)))
      refine ⟨C, ?_⟩
      filter_upwards [h2] with j hj x hx
      refine (norm_LN_le _ _).trans ?_
      calc _ ≤ Real.sqrt C * Real.sqrt C := by
            gcongr
            · exact hj _ (.inl ⟨x, hx, rfl⟩)
            · exact hj _ (.inr ⟨x, hx, rfl⟩)
        _ = C := Real.mul_self_sqrt hC
    · simpa only [Complex.conj_conj] using H.tendsto_diagN happ z
  have h2 := h1.comp (fun x : ℂ × ℂ ↦ (x.1, conj x.2))
    (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd))
  simpa only [Function.comp_def, Complex.conj_conj] using h2

end AKMW.Assembly

end
