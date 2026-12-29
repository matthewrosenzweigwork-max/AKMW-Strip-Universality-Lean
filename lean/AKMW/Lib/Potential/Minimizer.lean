module

public import AKMW.Lib.Potential.Variation
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Minimizers of the energy over the plane

`IsMinimizer Q σ` is the common form of the unrestricted problem and of the local droplet problem
(with `Q` replaced by `+∞` off `D`). A minimizer has finite energy.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

/-- `σ` minimizes the energy among all compactly supported probability measures, for a lower
semicontinuous potential that is finite on a set of positive area. -/
structure IsMinimizer (Q : ℂ → EReal) (σ : Measure ℂ) : Prop where
  ne_bot : ∀ z, Q z ≠ ⊥
  lsc : LowerSemicontinuous Q
  finite_area : ∃ S : Set ℂ, volume S ≠ 0 ∧ ∀ z ∈ S, Q z ≠ ⊤
  prob : IsProbabilityMeasure σ
  compact : IsCompact σ.support
  le : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → IsCompact ν.support → energy Q σ ≤ energy Q ν

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- Area on a bounded set where `Q` is bounded above has finite energy. -/
theorem finiteEnergy_volume (hb : ∀ z, Q z ≠ ⊥) (hQ : LowerSemicontinuous Q) {T : Set ℂ}
    (hT : MeasurableSet T) {R M : ℝ} (hTR : T ⊆ closedBall 0 R) (hM : ∀ z ∈ T, Q z ≤ M) :
    FiniteEnergy Q (volume.restrict T) := by
  obtain ⟨m, hm⟩ := exists_lower_bound hQ hb (isCompact_closedBall (0 : ℂ) R)
  have hle : volume.restrict T ≤ (1 : ℝ≥0∞) • volume.restrict (closedBall (0 : ℂ) R) := by
    rw [one_smul]; exact Measure.restrict_mono hTR le_rfl
  have : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hTR).trans_lt measure_closedBall_lt_top⟩
  have hT' : ∀ᵐ z ∂volume.restrict T, z ∈ T := ae_restrict_mem hT
  have hfin : ∀ z ∈ T, Q z = ((Q z).toReal : EReal) := fun z hz ↦
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM z hz)) (hb z)).symm
  refine ⟨inferInstance, ?_, ?_, hT'.mono hfin, ?_, fun z ↦ measure_singleton z⟩
  · refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset Measure.isClosed_support ?_
    exact Measure.support_subset_of_isClosed isClosed_closedBall (hT'.mono fun z hz ↦ hTR hz)
  · refine Integrable.of_bound hQ.measurable.ereal_toReal.aestronglyMeasurable (|m| + |M|)
      (hT'.mono fun z hz ↦ ?_)
    have h1 := hm z (hTR hz)
    have h2 := hM z hz
    rw [hfin z hz, EReal.coe_le_coe_iff] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le m, abs_nonneg M]
    · linarith [le_abs_self M, abs_nonneg m]
  · exact integrable_log_prod ENNReal.one_ne_top hle
      (hT'.mono fun z hz ↦ mem_closedBall_zero_iff.1 (hTR hz))

/-- The bounded sets on which `Q` is bounded above by `n`. -/
@[expose] noncomputable def level (Q : ℂ → EReal) (n : ℕ) : Set ℂ :=
  {z | Q z ≤ ((n : ℝ) : EReal)} ∩ closedBall 0 n

theorem measurableSet_level (hQ : LowerSemicontinuous Q) (n : ℕ) : MeasurableSet (level Q n) :=
  (measurableSet_le hQ.measurable measurable_const).inter measurableSet_closedBall

theorem exists_mem_level {z : ℂ} (hz : Q z ≠ ⊤) : ∃ n, z ∈ level Q n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Q z).toReal ‖z‖)
  refine ⟨n, ?_, mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hn)⟩
  exact (EReal.le_coe_toReal hz).trans (EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans hn))

theorem finiteEnergy_level (hb : ∀ z, Q z ≠ ⊥) (hQ : LowerSemicontinuous Q) (n : ℕ) :
    FiniteEnergy Q (volume.restrict (level Q n)) :=
  finiteEnergy_volume hb hQ (measurableSet_level hQ n) inter_subset_right fun _ hz ↦ hz.1

/-- There is a probability measure of finite energy. -/
theorem exists_finiteEnergy (hb : ∀ z, Q z ≠ ⊥) (hQ : LowerSemicontinuous Q)
    (hS : ∃ S : Set ℂ, volume S ≠ 0 ∧ ∀ z ∈ S, Q z ≠ ⊤) :
    ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ FiniteEnergy Q ν := by
  obtain ⟨S, hS0, hS1⟩ := hS
  obtain ⟨n, hn⟩ : ∃ n, volume (level Q n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hS0 (measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null hcon))
    exact mem_iUnion.2 (exists_mem_level (hS1 z hz))
  have h1 := finiteEnergy_level hb hQ n
  have := h1.finite
  have hu : (volume.restrict (level Q n)) univ ≠ 0 := by rwa [Measure.restrict_apply_univ]
  exact ⟨_, ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hu
    (measure_ne_top _ _)]⟩, h1.smul (ENNReal.inv_ne_top.2 hu)⟩

/-- A minimizer has finite energy. -/
theorem IsMinimizer.finiteEnergy (h : IsMinimizer Q σ) : FiniteEnergy Q σ := by
  have := h.prob
  obtain ⟨ν, hν, hE⟩ := exists_finiteEnergy h.ne_bot h.lsc h.finite_area
  obtain ⟨m, hm⟩ := exists_lower_bound h.lsc h.ne_bot h.compact
  refine finiteEnergy_of_ne_top h.lsc.measurable.aemeasurable h.compact
    ((ae_mem_support σ).mono hm) ?_
  exact ne_top_of_le_ne_top hE.ne_top (h.le ν hν hE.compact)

/-- For a compactly supported finite measure, `log⁺ |w|` is integrable. -/
theorem integrable_posLog [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    Integrable (fun w : ℂ ↦ Real.posLog ‖w‖) μ := by
  obtain ⟨R, hR0, hR⟩ := exists_ae_norm_le hμ
  refine Integrable.of_bound (by fun_prop) (Real.posLog R) (hR.mono fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg Real.posLog_nonneg]
  exact Real.posLog_le_posLog (by linarith [norm_nonneg z]) hz

/-- For almost every `z` the logarithm centered at `z` is integrable. -/
theorem ae_integrable_log [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    ∀ᵐ z ∂(volume : Measure ℂ), Integrable (fun w ↦ Real.log ‖z - w‖) μ :=
  μ.ae_integrable_logarithmicKernel (integrable_posLog hμ)

end AKMW.Potential

end
