module

public import AKMW.Lib.Potential.LogEnergy
public import AKMW.Lib.Potential.FiniteEnergy
public import AKMW.Defs.IsEquilibrium

/-!
# The variational conditions are sufficient

A probability measure with bounded density whose potential satisfies `c + 2 U ≤ Q` on `E` and
`Q = c + 2 U` almost everywhere for the measure, with `U z = ∫ log |z - w| dσ(w)`, minimizes the
weighted energy among the measures carried by `E`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

open AKMW.Potential

/-- The logarithmic energy is concave on probability measures. -/
theorem logEnergy_concave {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : ∀ z, μ {z} = 0) (hν0 : ∀ z, ν {z} = 0)
    (hμ : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod μ))
    (hν : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (ν.prod ν))
    (hμν : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod ν)) :
    (∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ) + ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod ν ≤
      2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod ν := by
  by_cases h : 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod ν ≤
      (∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ) + ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod ν
  · have := eq_of_logEnergy_le hμ0 hν0 hμ hν hμν h
    subst this
    linarith
  · exact (not_le.1 h).le

/-- **The variational conditions are sufficient** for a probability measure of bounded density and
bounded support, if `Q` is lower semicontinuous on `ℂ` and nowhere `-∞`. -/
theorem isEquilibrium_of_variational {E : Set ℂ} {Q : ℂ → EReal} {σ : Measure ℂ} {R : ℝ}
    {k : ℝ≥0∞} [IsProbabilityMeasure σ] (hb : ∀ z, Q z ≠ ⊥) (hQ : LowerSemicontinuous Q)
    (hk : k ≠ ⊤) (hσ : σ ≤ k • volume.restrict (closedBall 0 R)) (hE : σ Eᶜ = 0) (c : ℝ)
    (hle : ∀ z ∈ E, ((c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ : ℝ) : EReal) ≤ Q z)
    (heq : ∀ᵐ z ∂σ, Q z = ((c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ : ℝ) : EReal)) :
    IsEquilibrium E Q σ := by
  have hsupp : IsCompact σ.support := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset Measure.isClosed_support
      (Measure.support_subset_of_isClosed isClosed_closedBall ?_)
    have h1 : σ (closedBall 0 R)ᶜ = 0 :=
      le_antisymm ((hσ _).trans (by
        rw [smul_apply, Measure.restrict_apply' measurableSet_closedBall,
          compl_inter_self, measure_empty, smul_zero])) zero_le
    exact mem_ae_iff.2 h1
  have hσR : ∀ᵐ w ∂σ, ‖w‖ ≤ R := by
    have h1 : ∀ᵐ w ∂σ, w ∈ σ.support := ae_mem_support σ
    have h2 : σ.support ⊆ closedBall 0 R :=
      Measure.support_subset_of_isClosed isClosed_closedBall (mem_ae_iff.2
        (le_antisymm ((hσ _).trans (by
          rw [smul_apply, Measure.restrict_apply' measurableSet_closedBall,
            compl_inter_self, measure_empty, smul_zero])) zero_le))
    exact h1.mono fun w hw ↦ mem_closedBall_zero_iff.1 (h2 hw)
  have hatom : ∀ z, σ {z} = 0 := fun z ↦
    le_antisymm ((hσ _).trans (by
      have h1 : (volume.restrict (closedBall (0 : ℂ) R)) {z} = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans (measure_singleton z).le) zero_le
      rw [smul_apply, h1, smul_zero]))
      zero_le
  have hlog : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod σ) :=
    integrable_log_prod hk hσ hσR
  have hU : Integrable (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) σ := hlog.integral_prod_left
  have heq' : ∀ᵐ z ∂σ, (Q z).toReal = c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ :=
    heq.mono fun z hz ↦ by rw [hz, EReal.toReal_coe]
  have hint : Integrable (fun z ↦ (Q z).toReal) σ :=
    ((integrable_const c).add (hU.const_mul 2)).congr (heq'.mono fun z hz ↦ hz.symm)
  have hFσ : FiniteEnergy Q σ :=
    ⟨inferInstance, hsupp, hint, heq.mono fun z hz ↦ by rw [hz, EReal.toReal_coe], hlog, hatom⟩
  have hIσ : ∫ z, (Q z).toReal ∂σ = c + 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂σ.prod σ := by
    rw [integral_congr_ae heq', integral_add (integrable_const c) (hU.const_mul 2),
      integral_const, integral_const_mul, ← integral_prod _ hlog]
    simp
  refine ⟨inferInstance, hsupp, hE, fun ν hν hνc hνE ↦ ?_⟩
  by_cases htop : energy Q ν = ⊤
  · rw [htop]; exact le_top
  obtain ⟨m, hm⟩ := exists_lower_bound hQ hb hνc
  have hFν : FiniteEnergy Q ν := finiteEnergy_of_ne_top hQ.measurable.aemeasurable hνc
    ((ae_mem_support ν).mono hm) htop
  obtain ⟨R', -, hR'⟩ := exists_ae_norm_le hνc
  have hx : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (ν.prod σ) := by
    refine integrable_log_prod (R := max R R') hk (hσ.trans ?_)
      (hR'.mono fun z hz ↦ hz.trans (le_max_right _ _))
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    exact le_max_left _ _
  have hUν : Integrable (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) ν := hx.integral_prod_left
  have hIν : c + 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod σ ≤ ∫ z, (Q z).toReal ∂ν := by
    have h1 : ∫ z, (c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂ν =
        c + 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod σ := by
      rw [integral_add (integrable_const c) (hUν.const_mul 2), integral_const, integral_const_mul,
        ← integral_prod _ hx]
      simp
    rw [← h1]
    refine integral_mono_ae ((integrable_const c).add (hUν.const_mul 2)) hFν.intQ ?_
    have h2 : ∀ᵐ z ∂ν, z ∈ E := mem_ae_iff.2 hνE
    filter_upwards [h2, hFν.aeQ] with z h3 h4
    have h5 := hle z h3
    rw [h4] at h5
    exact EReal.coe_le_coe_iff.1 h5
  have hcon := logEnergy_concave hFν.noAtom hFσ.noAtom hFν.intLog hFσ.intLog hx
  rw [hFσ.energy_eq, hFν.energy_eq, EReal.coe_le_coe_iff, hIσ]
  linarith

end AKMW.Examples

end
