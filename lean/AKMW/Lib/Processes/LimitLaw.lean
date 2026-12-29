module

public import AKMW.Lib.Processes.WindowMoments
public import AKMW.Lib.Processes.Glue
public import AKMW.Defs.ConvergesLocallyInTV
public import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# The limit law

Laws of finite configurations whose correlation densities converge in `L¹` on bounded windows, with
bounds `C^k`, converge in total variation on every bounded window to one law on the point measures
of `ℂ`, whose factorial count moments are the integrals of the limit densities.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {P : ℕ → Measure (PointMeasure ℂ)} {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ}
  {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

theorem restrict_comp_restrict {E F : Set ℂ} (hE : MeasurableSet E) (h : E ⊆ F) :
    (fun ξ : PointMeasure ℂ ↦ ξ.restrict E) ∘ (fun ξ : PointMeasure ℂ ↦ ξ.restrict F) =
      fun ξ : PointMeasure ℂ ↦ ξ.restrict E := by
  funext ξ
  rw [comp_apply, PointMeasure.restrict_restrict _ hE, inter_eq_left.2 h]

/-- Laws which are limits of the same sequence, uniformly over measurable sets, agree. -/
theorem measure_eq_of_tendsto {X : Type*} [MeasurableSpace X] {μ : ℕ → Measure X} {Q Q' : Measure X}
    [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (h : ∀ A, MeasurableSet A → Tendsto (fun j ↦ (μ j).real A) atTop (𝓝 (Q.real A)))
    (h' : ∀ A, MeasurableSet A → Tendsto (fun j ↦ (μ j).real A) atTop (𝓝 (Q'.real A))) :
    Q = Q' := by
  refine Measure.ext fun A hA ↦ ?_
  have h1 := tendsto_nhds_unique (h A hA) (h' A hA)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h1

/-- Existence of the limit law, convergence in total variation on bounded windows, and the
factorial count moments of the limit. -/
theorem DensityLimit.exists_limit_law (h : DensityLimit P ρ r) :
    ∃ P' : Measure (PointMeasure ℂ), IsProbabilityMeasure P' ∧ ConvergesLocallyInTV P P' ∧
      ∀ (m n : ℕ) (B : Fin m → Set ℂ) (c : Fin n → Fin m), (∀ j, MeasurableSet (B j)) →
        (∀ j, Bornology.IsBounded (B j)) → Pairwise (Disjoint on B) →
        ∫⁻ ξ, ξ.factorialCountMoment B c ∂P' =
          ∫⁻ z in univ.pi fun i ↦ B (c i), ENNReal.ofReal (r n z) ∂Measure.pi fun _ ↦ area := by
  set E : ℕ → Set ℂ := fun n ↦ Metric.closedBall 0 n with hEdef
  have hE (n : ℕ) : MeasurableSet (E n) := Metric.isClosed_closedBall.measurableSet
  have hEb (n : ℕ) : Bornology.IsBounded (E n) := Metric.isBounded_closedBall
  have hEm : Monotone E := fun m n hmn ↦ Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
  have hcovb (K : Set ℂ) (hK : Bornology.IsBounded K) : ∃ n, K ⊆ E n := by
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, hR.trans (Metric.closedBall_subset_closedBall hn)⟩
  have hprob : ∀ᶠ j in atTop, IsProbabilityMeasure (P j) :=
    h.hasDensities.mono fun j hj ↦ hj.isProbabilityMeasure
  choose Q hQ _ δ hδ hu using fun n ↦ h.exists_window_law (hE n) (hEb n)
  have hlim (n : ℕ) (A : Set (PointMeasure ℂ)) (hA : MeasurableSet A) :
      Tendsto (fun j ↦ ((P j).map fun ξ ↦ ξ.restrict (E n)).real A) atTop (𝓝 ((Q n).real A)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ (hδ n)
    filter_upwards [hu n] with j hj
    exact hj A hA
  have hr (n : ℕ) := PointMeasure.measurable_restrict (hE n)
  -- restricting a window law gives the window law
  have hres {n n' : ℕ} (hn : n ≤ n') : (Q n').map (fun ξ ↦ ξ.restrict (E n)) = Q n := by
    have := hQ n
    have := hQ n'
    refine measure_eq_of_tendsto (μ := fun j ↦ (P j).map fun ξ ↦ ξ.restrict (E n))
      (fun A hA ↦ ?_) (hlim n)
    have h1 := hlim n' _ (hr n hA)
    rw [map_measureReal_apply (hr n) hA]
    refine h1.congr fun j ↦ ?_
    rw [← map_measureReal_apply (hr n) hA, Measure.map_map (hr n) (hr n'),
      restrict_comp_restrict (hE n) (hEm hn)]
  obtain ⟨P', hP', hP'E⟩ := exists_glued_law hE hEb hEm (fun K hK ↦ hcovb K hK.isBounded) hQ
    (fun n ↦ hres le_rfl) fun n ↦ hres n.le_succ
  have htvE (n : ℕ) : Tendsto (fun j ↦ etvDist ((P j).map fun ξ ↦ ξ.restrict (E n)) (Q n))
      atTop (𝓝 0) := by
    have := hQ n
    refine tendsto_etvDist_of_uniform (hprob.mono fun j hj ↦ inferInstance) (hδ n) (hu n)
  refine ⟨P', hP', fun B hB hBb ↦ ?_, fun m n B c hB hBb hd ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hcovb B hBb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htvE n)
      (fun _ ↦ zero_le) fun j ↦ ?_
    have hBr := PointMeasure.measurable_restrict hB
    have h1 (μ : Measure (PointMeasure ℂ)) : μ.map (fun ξ ↦ ξ.restrict B) =
        (μ.map fun ξ ↦ ξ.restrict (E n)).map fun ξ ↦ ξ.restrict B := by
      rw [Measure.map_map hBr (hr n), restrict_comp_restrict hB hn]
    beta_reduce
    rw [h1 (P j), h1 P', hP'E n]
    exact etvDist_map_le _ _ hBr
  · obtain ⟨N, hN⟩ := hcovb (⋃ j, B j) ((Bornology.isBounded_iUnion).2 hBb)
    have hBE (j : Fin m) : B j ⊆ E N := (subset_iUnion B j).trans hN
    have := hQ N
    have hf := PointMeasure.measurable_factorialCountMoment hB c
    have hfr (ξ : PointMeasure ℂ) :
        (ξ.restrict (E N)).factorialCountMoment B c = ξ.factorialCountMoment B c := by
      simp only [PointMeasure.factorialCountMoment_def, PointMeasure.count_restrict _ _ (hB _),
        inter_eq_left.2 (hBE _)]
    have hmap (μ : Measure (PointMeasure ℂ)) {f : PointMeasure ℂ → ℝ≥0∞} (hf : Measurable f) :
        ∫⁻ ξ, f ξ ∂(μ.map fun ξ ↦ ξ.restrict (E N)) = ∫⁻ ξ, f (ξ.restrict (E N)) ∂μ :=
      lintegral_map hf (hr N)
    have h1 : ∫⁻ ξ, ξ.factorialCountMoment B c ∂P' = ∫⁻ ξ, ξ.factorialCountMoment B c ∂Q N := by
      rw [← hP'E N, hmap P' hf]
      simp_rw [hfr]
    rw [h1]
    obtain ⟨C, hC0, hCρ, hCr⟩ := h.bound (E N) (hE N) (hEb N)
    have hsub : (univ.pi fun i ↦ B (c i)) ⊆ univ.pi fun _ : Fin n ↦ E N :=
      pi_mono fun i _ ↦ hBE (c i)
    refine lintegral_eq_of_tendsto_etvDist
      (μ := fun j ↦ (P j).map fun ξ ↦ ξ.restrict (E N))
      (hprob.mono fun j hj ↦ inferInstance) (htvE N) hf
      (M := ((n * 2).factorial : ℝ≥0∞) *
        ∑' k : ℕ, ENNReal.ofReal ((2 * C * area.real (E N)) ^ k / k.factorial))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (Real.summable_pow_div_factorial _).tsum_ofReal_ne_top) ?_ ?_
    · filter_upwards [h.hasDensities, hCρ] with j hj hjC
      rw [hmap _ (hf.pow_const 2)]
      simp_rw [hfr]
      exact hj.lintegral_factorialCountMoment_sq_le c (hE N) (hEb N) hBE hC0 hjC
    · have h2 : Tendsto (fun j ↦ ∫⁻ z in univ.pi fun i ↦ B (c i), ENNReal.ofReal (ρ j n z)
          ∂Measure.pi fun _ ↦ area) atTop (𝓝 (∫⁻ z in univ.pi fun i ↦ B (c i),
            ENNReal.ofReal (r n z) ∂Measure.pi fun _ ↦ area)) := by
        refine tendsto_lintegral_ofReal (h.hasDensities.mono fun j hj ↦ hj.measurable n)
          (h.measurable n) ?_ ?_
        · have h3 := (integrableOn_window (h.measurable n) (hEb N) (hCr n)).mono_set hsub
          refine ne_top_of_le_ne_top h3.2.ne (lintegral_mono fun z ↦ ?_)
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (h.tendsto n (E N) (hE N) (hEb N)) (fun _ ↦ zero_le)
            fun j ↦ lintegral_mono_set hsub
      refine h2.congr' ?_
      filter_upwards [h.hasDensities] with j hj
      rw [hmap _ hf]
      simp_rw [hfr]
      exact (hj.lintegral_factorialCountMoment hB hd c).symm

end AKMW.Processes

end
