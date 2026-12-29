module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Topology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Countably many test functions for the vague topology

The vague topology on the point measures of `ℂ` is induced by the integrals of countably many
continuous functions of compact support.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal CompactlySupported

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

/-- A continuous cutoff: `1` on `‖z‖ ≤ m`, `0` on `‖z‖ ≥ m + 1`. -/
def cutoff (m : ℕ) (z : ℂ) : ℝ := max 0 (min 1 (m + 1 - ‖z‖))

theorem continuous_cutoff (m : ℕ) : Continuous (cutoff m) := by unfold cutoff; fun_prop

theorem cutoff_nonneg (m : ℕ) (z : ℂ) : 0 ≤ cutoff m z := le_max_left _ _

theorem cutoff_eq_one {m : ℕ} {z : ℂ} (h : ‖z‖ ≤ m) : cutoff m z = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_eq_zero {m : ℕ} {z : ℂ} (h : (m : ℝ) + 1 ≤ ‖z‖) : cutoff m z = 0 := by
  unfold cutoff
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem hasCompactSupport_cutoff_mul (m : ℕ) (g : ℂ → ℝ) :
    HasCompactSupport fun z ↦ cutoff m z * g z := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (m + 1)) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  rw [cutoff_eq_zero hz.le, zero_mul]

/-- The test functions `χ_m` and `χ_m g_i`, with `g_i` dense in `C(ℂ, ℝ)`. -/
def test (p : ℕ × Option ℕ) : C_c(ℂ, ℝ) where
  toFun z := cutoff p.1 z * p.2.elim 1 (fun i ↦ TopologicalSpace.denseSeq C(ℂ, ℝ) i z)
  continuous_toFun := by
    refine (continuous_cutoff _).mul ?_
    cases p.2 with
    | none => exact continuous_const
    | some i => exact (TopologicalSpace.denseSeq C(ℂ, ℝ) i).continuous
  hasCompactSupport' := hasCompactSupport_cutoff_mul _ _

theorem test_none (m : ℕ) (z : ℂ) : test (m, none) z = cutoff m z := mul_one _

theorem test_some (m i : ℕ) (z : ℂ) :
    test (m, some i) z = cutoff m z * TopologicalSpace.denseSeq C(ℂ, ℝ) i z := rfl

theorem test_eq_zero {p : ℕ × Option ℕ} {z : ℂ} (h : (p.1 : ℝ) + 1 ≤ ‖z‖) : test p z = 0 := by
  change cutoff p.1 z * _ = 0
  rw [cutoff_eq_zero h, zero_mul]

theorem integrable_test (ξ : PointMeasure ℂ) (f : C_c(ℂ, ℝ)) : Integrable f (ξ : Measure ℂ) :=
  (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport

/-- The vector of the integrals of the countably many test functions. -/
def testIntegrals (ξ : PointMeasure ℂ) (p : ℕ × Option ℕ) : ℝ := ∫ z, test p z ∂(ξ : Measure ℂ)

theorem continuous_testIntegrals : Continuous testIntegrals :=
  continuous_pi fun p ↦ PointMeasure.continuous_integral (test p)

/-- Every compactly supported test function is approximated by one of the countably many. -/
theorem exists_test_approx (f : C_c(ℂ, ℝ)) :
    ∃ m : ℕ, ∀ δ > 0, ∃ i : ℕ, ∀ z, |f z - test (m, some i) z| ≤ δ * test (m, none) z := by
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_ge r
  refine ⟨m, fun δ hδ ↦ ?_⟩
  have hK : IsCompact (closedBall (0 : ℂ) (m + 1)) := isCompact_closedBall _ _
  have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 f.toContinuousMap)) _ hK
  rw [Metric.tendstoUniformlyOn_iff] at h1
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq C(ℂ, ℝ)).mem_nhds (h1 δ hδ)
  refine ⟨i, fun z ↦ ?_⟩
  rw [test_none, test_some]
  by_cases hz : ‖z‖ ≤ m + 1
  · have h2 : dist (f z) (TopologicalSpace.denseSeq C(ℂ, ℝ) i z) < δ :=
      hi z (mem_closedBall_zero_iff.2 hz)
    have h3 : f z = cutoff m z * f z := by
      by_cases hz' : ‖z‖ ≤ m
      · rw [cutoff_eq_one hz', one_mul]
      · have : f z = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun h ↦ hz' ((hr z h).trans hm)
        rw [this, mul_zero]
    rw [h3, ← mul_sub, abs_mul, abs_of_nonneg (cutoff_nonneg m z), mul_comm]
    exact mul_le_mul_of_nonneg_right h2.le (cutoff_nonneg m z)
  · have h4 : f z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hz ((hr z h).trans (hm.trans (by linarith)))
    rw [h4, cutoff_eq_zero (not_le.1 hz).le]
    simp

/-- The integrals of countably many test functions induce the vague topology. -/
theorem isInducing_testIntegrals : IsInducing testIntegrals := by
  rw [isInducing_iff_nhds]
  intro ξ
  refine le_antisymm (map_le_iff_le_comap.1 continuous_testIntegrals.continuousAt) ?_
  rw [← tendsto_id']
  refine PointMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  obtain ⟨m, hm⟩ := exists_test_approx f
  have hlim (p : ℕ × Option ℕ) : Tendsto (fun η : PointMeasure ℂ ↦ testIntegrals η p)
      (comap testIntegrals (𝓝 (testIntegrals ξ))) (𝓝 (testIntegrals ξ p)) :=
    ((continuous_apply p).tendsto (testIntegrals ξ)).comp
      (tendsto_comap (f := testIntegrals) (x := 𝓝 (testIntegrals ξ)))
  have happ {δ : ℝ} {i : ℕ} (hi : ∀ z, |f z - test (m, some i) z| ≤ δ * test (m, none) z)
      (η : PointMeasure ℂ) :
      |∫ z, f z ∂(η : Measure ℂ) - testIntegrals η (m, some i)| ≤
        δ * testIntegrals η (m, none) := by
    unfold testIntegrals
    rw [← integral_sub (integrable_test η f) (integrable_test η _), ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono
      ((integrable_test η f).sub (integrable_test η _)).abs
      ((integrable_test η _).const_mul δ) hi)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c := testIntegrals ξ (m, none) with hc
  have hc0 : 0 ≤ c := integral_nonneg fun z ↦ by rw [test_none]; exact cutoff_nonneg m z
  have hδ : 0 < ε / (2 * c + 3) := by positivity
  obtain ⟨i, hi⟩ := hm _ hδ
  filter_upwards [(Metric.tendsto_nhds.1 (hlim (m, none))) 1 one_pos,
    (Metric.tendsto_nhds.1 (hlim (m, some i))) _ hδ] with η h1 h2
  rw [Real.dist_eq] at h1 h2 ⊢
  have h3 := happ hi η
  have h4 := happ hi ξ
  have h5 : testIntegrals η (m, none) ≤ c + 1 := by linarith [(abs_lt.1 h1).2]
  have h6 : ε / (2 * c + 3) * testIntegrals η (m, none) ≤ ε / (2 * c + 3) * (c + 1) := by gcongr
  have h7 : ε / (2 * c + 3) * (c + 1) + ε / (2 * c + 3) + ε / (2 * c + 3) * c < ε := by
    rw [← mul_add_one, ← mul_add, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [abs_lt] at h2 ⊢
  rw [abs_le] at h3 h4
  simp only [id_eq]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h2.1, h2.2]

end AKMW.Processes

end
