module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moments under convergence in total variation

Integrals of bounded functions converge under convergence in total variation. Integrals of an
unbounded nonnegative function converge if its second moments are bounded.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

public section

namespace AKMW.Processes

variable {X : Type*} [MeasurableSpace X] {μ : ℕ → Measure X} {Q : Measure X}

/-- Integrals of bounded functions converge under convergence in total variation. -/
theorem tendsto_integral_of_etvDist (hμ : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    [IsProbabilityMeasure Q] (h : Tendsto (fun j ↦ etvDist (μ j) Q) atTop (𝓝 0)) {f : X → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun j ↦ ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have h1 : Tendsto (fun j ↦ C * tvDist (μ j) Q) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul C
    simpa [tvDist] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [hμ] with j hj
  exact norm_integral_sub_integral_le_mul_tvDist hf.aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ hC) (ae_of_all _ hC)

/-- Truncated integrals converge under convergence in total variation. -/
theorem tendsto_lintegral_min (hμ : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    [IsProbabilityMeasure Q] (h : Tendsto (fun j ↦ etvDist (μ j) Q) atTop (𝓝 0)) {f : X → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) :
    Tendsto (fun j ↦ ∫⁻ x, min (f x) n ∂μ j) atTop (𝓝 (∫⁻ x, min (f x) n ∂Q)) := by
  have hne (x : X) : min (f x) n ≠ ∞ := (min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n) |>.ne
  have hle (x : X) : (min (f x) n).toReal ≤ n := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (f x) (n : ℝ≥0∞))
    simpa using this
  have hm : Measurable fun x ↦ (min (f x) n).toReal := (hf.min measurable_const).ennreal_toReal
  have hval (ν : Measure X) [IsProbabilityMeasure ν] :
      ∫⁻ x, min (f x) n ∂ν = ENNReal.ofReal (∫ x, (min (f x) n).toReal ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    · exact lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (hne x)).symm
    · refine Integrable.of_bound hm.aestronglyMeasurable n (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hle x
  rw [hval Q]
  refine (ENNReal.tendsto_ofReal (tendsto_integral_of_etvDist hμ h hm (C := n) fun x ↦ ?_)).congr' ?_
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact hle x
  · filter_upwards [hμ] with j hj
    exact (hval (μ j)).symm

/-- Moments with bounded second moments pass to the limit in total variation. -/
theorem lintegral_eq_of_tendsto_etvDist (hμ : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    [IsProbabilityMeasure Q] (h : Tendsto (fun j ↦ etvDist (μ j) Q) atTop (𝓝 0)) {f : X → ℝ≥0∞}
    (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞) (h2 : ∀ᶠ j in atTop, ∫⁻ x, f x ^ 2 ∂μ j ≤ M)
    {l : ℝ≥0∞} (hl : Tendsto (fun j ↦ ∫⁻ x, f x ∂μ j) atTop (𝓝 l)) : ∫⁻ x, f x ∂Q = l := by
  have hmin (n : ℕ) : Measurable fun x ↦ min (f x) n := hf.min measurable_const
  refine le_antisymm ?_ ?_
  · have h3 : ∫⁻ x, f x ∂Q = ⨆ n : ℕ, ∫⁻ x, min (f x) n ∂Q := by
      rw [← lintegral_iSup hmin fun m n hmn x ↦ min_le_min_left _ (by exact_mod_cast hmn)]
      refine lintegral_congr fun x ↦ ?_
      refine le_antisymm ?_ (iSup_le fun n ↦ min_le_left _ _)
      by_cases hx : f x = ∞
      · simp only [hx, min_eq_right le_top, ENNReal.iSup_natCast, le_refl]
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx
        exact (min_eq_left hn.le).symm.le.trans (le_iSup (fun n : ℕ ↦ min (f x) n) n)
    rw [h3]
    exact iSup_le fun n ↦ le_of_tendsto_of_tendsto' (tendsto_lintegral_min hμ h hf n) hl
      fun j ↦ lintegral_mono fun x ↦ min_le_left _ _
  · have h4 (n : ℕ) (hn : n ≠ 0) : l ≤ ∫⁻ x, f x ∂Q + (n : ℝ≥0∞)⁻¹ * M := by
      have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
      have h5 (x : X) : f x ≤ min (f x) n + (n : ℝ≥0∞)⁻¹ * f x ^ 2 := by
        rcases le_total (f x) n with hx | hx
        · rw [min_eq_left hx]; exact le_self_add
        · refine le_trans ?_ le_add_self
          calc f x = (n : ℝ≥0∞)⁻¹ * (n * f x) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]
            _ ≤ (n : ℝ≥0∞)⁻¹ * f x ^ 2 := by rw [sq]; gcongr
      have h6 : ∀ᶠ j in atTop, ∫⁻ x, f x ∂μ j ≤ ∫⁻ x, min (f x) n ∂μ j + (n : ℝ≥0∞)⁻¹ * M := by
        filter_upwards [h2] with j hj
        calc ∫⁻ x, f x ∂μ j ≤ ∫⁻ x, (min (f x) n + (n : ℝ≥0∞)⁻¹ * f x ^ 2) ∂μ j := lintegral_mono h5
          _ = ∫⁻ x, min (f x) n ∂μ j + (n : ℝ≥0∞)⁻¹ * ∫⁻ x, f x ^ 2 ∂μ j := by
              rw [lintegral_add_left (hmin n), lintegral_const_mul _ (hf.pow_const 2)]
          _ ≤ _ := by gcongr
      refine (le_of_tendsto_of_tendsto hl ((tendsto_lintegral_min hμ h hf n).add_const _) h6).trans ?_
      gcongr with x
      exact min_le_left _ _
    have h7 : Tendsto (fun n : ℕ ↦ ∫⁻ x, f x ∂Q + (n : ℝ≥0∞)⁻¹ * M) atTop
        (𝓝 (∫⁻ x, f x ∂Q + 0 * M)) :=
      tendsto_const_nhds.add
        (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hM))
    rw [zero_mul, add_zero] at h7
    refine ge_of_tendsto h7 ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact h4 n hn

end AKMW.Processes

end
