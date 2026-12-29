module

public import AKMW.Lib.Processes.OrderedPoints
public import AKMW.Lib.Processes.DilateL1
public import AKMW.Defs.ConvergesLocallyInTV
public import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Dilations of a point process converge in total variation in bounded windows (paper 730-742)

Let `P` be the law of a locally finite configuration whose factorial moment measures have locally
integrable densities, and `κ_N → 1`. Restrict to a disc of twice the radius, dilate by `κ_N`, and
restrict again. On the event of exactly `k` points the ordered points have an `L¹` density, and
dilations act continuously on `L¹(ℂ^k)`; the empty configuration does not change; the masses are
summable over `k`. So the dilated laws converge to `P` in total variation on every bounded Borel
set.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {P : Measure (PointMeasure ℂ)} {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E B : Set ℂ} {k : ℕ}

/-- Change of variables: the image of the measure with density `f` under multiplication by `κ` has
the density `κ^{-2k} f(· / κ)`. -/
theorem setLIntegral_dilFun {κ : ℝ} (hκ : κ ≠ 0) (f : (Fin k → ℂ) → ℝ) {S : Set (Fin k → ℂ)}
    (hS : MeasurableSet S) :
    ∫⁻ z in {z | (fun i ↦ (κ : ℂ) * z i) ∈ S}, ENNReal.ofReal (f z)
        ∂(Measure.pi fun _ : Fin k ↦ area) =
      ∫⁻ z in S, ENNReal.ofReal (dilFun κ f z) ∂Measure.pi fun _ : Fin k ↦ area := by
  have hp : 0 < κ ^ (2 * k) := (even_two_mul k).pow_pos hκ
  have hm : Measurable fun (z : Fin k → ℂ) (i : Fin k) ↦ (κ : ℂ) * z i :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  have hS' : MeasurableSet {z : Fin k → ℂ | (fun i ↦ (κ : ℂ) * z i) ∈ S} := hm hS
  set F : (Fin k → ℂ) → ℝ≥0∞ := {z : Fin k → ℂ | (fun i ↦ (κ : ℂ) * z i) ∈ S}.indicator
    fun z ↦ ENNReal.ofReal (f z) with hF
  have h1 (z : Fin k → ℂ) : S.indicator (fun z ↦ ENNReal.ofReal (dilFun κ f z)) z =
      ENNReal.ofReal (κ ^ (2 * k))⁻¹ * F fun i ↦ ((κ⁻¹ : ℝ) : ℂ) * z i := by
    have h2 : (fun i ↦ (κ : ℂ) * (((κ⁻¹ : ℝ) : ℂ) * z i)) = z := by
      funext i
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ, Complex.ofReal_one, one_mul]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, hF, indicator_of_mem (by rw [mem_ofPred_eq, h2]; exact hz), dilFun,
        ENNReal.ofReal_mul (inv_nonneg.2 hp.le)]
    · rw [indicator_of_notMem hz, hF, indicator_of_notMem (by rw [mem_ofPred_eq, h2]; exact hz),
        mul_zero]
  rw [← lintegral_indicator hS, ← lintegral_indicator hS']
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_dilation_pi hκ, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

/-- The events of exactly `k` points in a bounded window, `k ≥ 0`. -/
theorem measure_restrict_eq_tsum (P : Measure (PointMeasure ℂ)) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) :
    (P.map fun ξ ↦ ξ.restrict E) A =
      ∑' k : ℕ, P {ξ | ξ.count E = k ∧ ξ.restrict E ∈ A} := by
  have hr := PointMeasure.measurable_restrict hE
  rw [Measure.map_apply hr hA, ← measure_iUnion]
  · congr 1
    ext ξ
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun h ↦ ⟨(ξ.count E).toNat, ?_, h⟩, fun ⟨k, hk⟩ ↦ hk.2⟩
    exact (ENat.natCast_toNat (ξ.count_lt_top (isBounded_iff_isCompact_closure.1 hEb)).ne).symm
  · intro k l hkl
    refine disjoint_left.2 fun ξ h1 h2 ↦ hkl ?_
    exact Nat.cast_injective (R := ℕ∞) (h1.1.symm.trans h2.1)
  · exact fun k ↦ ((PointMeasure.measurable_count hE) (measurableSet_singleton _)).inter (hr hA)

/-- Source 735-742: the law of the configuration in `E` is a series over the number `k` of points,
with `L¹` densities for the ordered points. -/
theorem exists_densities [IsFiniteMeasure P] (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
    (hr : HasMomentDensities P r)
    (hri : ∀ k, 1 ≤ k → LocallyIntegrable (r k) (Measure.pi fun _ ↦ area)) :
    ∃ f : ∀ k : ℕ, (Fin k → ℂ) → ℝ, (∀ k, Integrable (f k) (Measure.pi fun _ ↦ area)) ∧
      (∀ k z, 0 ≤ f k z) ∧ ∀ A : Set (PointMeasure ℂ), MeasurableSet A →
        (P.map fun ξ ↦ ξ.restrict E) A =
          ∑' k, ∫⁻ z in {z | PointMeasure.ofTuple z ∈ A}, ENNReal.ofReal (f k z)
            ∂Measure.pi fun _ ↦ area := by
  obtain ⟨x, hx⟩ := exists_enumerates hE hEb
  have hrE (k : ℕ) (hk : 1 ≤ k) :
      IntegrableOn (r k) (univ.pi fun _ ↦ E) (Measure.pi fun _ ↦ area) := by
    have hc : IsCompact (univ.pi fun _ : Fin k ↦ closure E) :=
      isCompact_univ_pi fun _ ↦ hEb.isCompact_closure
    exact ((hri k hk).integrableOn_isCompact hc).mono_set (pi_mono fun _ _ ↦ subset_closure)
  choose f hf hf0 hfe using fun k ↦ hx.exists_density_orderedLaw hE hEb hr (hrE k)
  refine ⟨f, hf, hf0, fun A hA ↦ ?_⟩
  rw [measure_restrict_eq_tsum P hE hEb hA]
  refine tsum_congr fun k ↦ ?_
  have hS : MeasurableSet {z : Fin k → ℂ | PointMeasure.ofTuple z ∈ A} :=
    PointMeasure.measurable_ofTuple hA
  rw [← hx.orderedLaw_apply P k hA, hfe k, withDensity_apply _ hS]

/-- The law in `E` moves under a dilation by at most twice the sum over `k` of the `L¹` distances
of the densities of the ordered points. -/
theorem etvDist_dilate_le [IsFiniteMeasure P]
    {f : ∀ k : ℕ, (Fin k → ℂ) → ℝ} (hf : ∀ k, Integrable (f k) (Measure.pi fun _ ↦ area))
    (hfE : ∀ A : Set (PointMeasure ℂ), MeasurableSet A → (P.map fun ξ ↦ ξ.restrict E) A =
      ∑' k, ∫⁻ z in {z | PointMeasure.ofTuple z ∈ A}, ENNReal.ofReal (f k z)
        ∂Measure.pi fun _ ↦ area) {κ : ℝ} (hκ : κ ≠ 0) :
    etvDist ((P.map fun ξ ↦ ξ.restrict E).map (dilate κ)) (P.map fun ξ ↦ ξ.restrict E) ≤
      (∑' k, ∫⁻ z, ‖dilFun κ (f k) z - f k z‖ₑ ∂Measure.pi fun _ ↦ area) +
        ∑' k, ∫⁻ z, ‖dilFun κ (f k) z - f k z‖ₑ ∂Measure.pi fun _ ↦ area := by
  have h1 (A : Set (PointMeasure ℂ)) (hA : MeasurableSet A) :
      ((P.map fun ξ ↦ ξ.restrict E).map (dilate κ)) A =
        ∑' k, ∫⁻ z in {z | PointMeasure.ofTuple z ∈ A}, ENNReal.ofReal (dilFun κ (f k) z)
          ∂Measure.pi fun _ ↦ area := by
    rw [Measure.map_apply (measurable_dilate κ) hA, hfE _ (measurable_dilate κ hA)]
    refine tsum_congr fun k ↦ ?_
    have hS : MeasurableSet {z : Fin k → ℂ | PointMeasure.ofTuple z ∈ A} :=
      PointMeasure.measurable_ofTuple hA
    rw [← setLIntegral_dilFun hκ (f k) hS]
    congr 2
    ext z
    simp only [mem_ofPred_eq, mem_preimage, ofTuple_eq_cfg, dilate_cfg hκ]
  have h2 (a b : ℝ) : ENNReal.ofReal a ≤ ENNReal.ofReal b + ‖a - b‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [le_abs_self (a - b)]
  have hm (k : ℕ) : AEMeasurable (fun z ↦ ‖dilFun κ (f k) z - f k z‖ₑ)
      (Measure.pi fun _ ↦ area) :=
    ((integrable_dilFun hκ (hf k)).1.sub (hf k).1).eNorm
  have h3 (k : ℕ) (S : Set (Fin k → ℂ)) (u v : (Fin k → ℂ) → ℝ)
      (huv : ∀ z, ‖u z - v z‖ₑ = ‖dilFun κ (f k) z - f k z‖ₑ) :
      ∫⁻ z in S, ENNReal.ofReal (u z) ∂(Measure.pi fun _ ↦ area) ≤
        ∫⁻ z in S, ENNReal.ofReal (v z) ∂(Measure.pi fun _ ↦ area) +
          ∫⁻ z, ‖dilFun κ (f k) z - f k z‖ₑ ∂Measure.pi fun _ ↦ area := by
    refine (lintegral_mono fun z ↦ h2 (u z) (v z)).trans ?_
    simp_rw [huv]
    rw [lintegral_add_right' _ (hm k).restrict]
    gcongr
    exact Measure.restrict_le_self
  refine etvDist_le_of_forall_le_add (fun A hA ↦ ?_) fun A hA ↦ ?_
  · rw [h1 A hA, hfE A hA, ← tsum_add]
    exact tsum_le_tsum fun k ↦ h3 k _ _ _ fun z ↦ rfl
  · rw [h1 A hA, hfE A hA, ← tsum_add]
    exact tsum_le_tsum fun k ↦ h3 k _ _ _ fun z ↦ eNorm_sub_rev _ _

/-- The sum over `k` of the `L¹` distances tends to `0`: each term does, because dilations act
continuously on `L¹(ℂ^k)`, and the sum is dominated by twice the sum of the masses. -/
theorem tendsto_tsum_dilFun {f : ∀ k : ℕ, (Fin k → ℂ) → ℝ}
    (hf : ∀ k, Integrable (f k) (Measure.pi fun _ ↦ area))
    (hs : ∑' k, ∫⁻ z, ‖f k z‖ₑ ∂(Measure.pi fun _ ↦ area) ≠ ∞) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) :
    Tendsto (fun j ↦ ∑' k, ∫⁻ z, ‖dilFun (κ j) (f k) z - f k z‖ₑ ∂Measure.pi fun _ ↦ area) atTop
      (𝓝 0) := by
  have h3 := tendsto_lintegral_filter_of_dominated_convergence' (μ := Measure.count) (l := atTop)
    (F := fun j (k : ℕ) ↦ ∫⁻ z, ‖dilFun (κ j) (f k) z - f k z‖ₑ ∂Measure.pi fun _ ↦ area)
    (f := fun _ ↦ 0) (fun k ↦ 2 * ∫⁻ z, ‖f k z‖ₑ ∂Measure.pi fun _ ↦ area)
    (Eventually.of_forall fun j ↦ (measurable_of_countable _).aemeasurable) ?_ ?_ ?_
  · simpa only [lintegral_count, tsum_zero] using h3
  · filter_upwards [eventually_scale hκ] with j h4
    refine ae_of_all _ fun k ↦ ?_
    calc ∫⁻ z, ‖dilFun (κ j) (f k) z - f k z‖ₑ ∂(Measure.pi fun _ ↦ area)
        ≤ ∫⁻ z, (‖dilFun (κ j) (f k) z‖ₑ + ‖f k z‖ₑ) ∂(Measure.pi fun _ ↦ area) :=
          lintegral_mono fun z ↦ eNorm_sub_le
      _ = 2 * ∫⁻ z, ‖f k z‖ₑ ∂(Measure.pi fun _ ↦ area) := by
          rw [lintegral_add_right' _ (hf k).1.eNorm, lintegral_dilFun h4.1.ne', two_mul]
  · rw [lintegral_count, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hs
  · exact ae_of_all _ fun k ↦ tendsto_lintegral_dilFun hκ (hf k)

/-- Source 731-734: restrict to a set `E` that contains `B` and `κ⁻¹ B`, dilate, restrict to `B`;
these operations do not increase the total variation distance. -/
theorem etvDist_restrict_dilate_le (P : Measure (PointMeasure ℂ)) (hB : MeasurableSet B)
    (hE : MeasurableSet E) {κ : ℝ} (hκ : κ ≠ 0) (hBE : B ⊆ E)
    (hκE : ∀ z : ℂ, (κ : ℂ) * z ∈ B → z ∈ E) :
    etvDist ((P.map (dilate κ)).map fun ξ ↦ ξ.restrict B) (P.map fun ξ ↦ ξ.restrict B) ≤
      etvDist ((P.map fun ξ ↦ ξ.restrict E).map (dilate κ)) (P.map fun ξ ↦ ξ.restrict E) := by
  have hrB := PointMeasure.measurable_restrict hB
  have hrE := PointMeasure.measurable_restrict hE
  have h1 : (P.map (dilate κ)).map (fun ξ ↦ ξ.restrict B) =
      ((P.map fun ξ ↦ ξ.restrict E).map (dilate κ)).map fun ξ ↦ ξ.restrict B := by
    rw [Measure.map_map hrB (measurable_dilate κ), Measure.map_map (measurable_dilate κ) hrE,
      Measure.map_map hrB ((measurable_dilate κ).comp hrE)]
    congr 1
    funext ξ
    exact (restrict_dilate_restrict hκ hB hκE ξ).symm
  have h2 : (P.map fun ξ ↦ ξ.restrict B) =
      (P.map fun ξ ↦ ξ.restrict E).map fun ξ ↦ ξ.restrict B := by
    rw [Measure.map_map hrB hrE]
    congr 1
    funext ξ
    refine PointMeasure.ext ?_
    rw [Function.comp_apply, PointMeasure.toMeasure_restrict, PointMeasure.toMeasure_restrict,
      PointMeasure.toMeasure_restrict, Measure.restrict_restrict_of_subset hBE]
  rw [h1, h2]
  exact etvDist_map_le _ _ hrB

/-- A bounded set `B` and the sets `κ⁻¹ B`, `κ > 1/2`, lie in one disc. -/
theorem exists_window (hBb : Bornology.IsBounded B) :
    ∃ E : Set ℂ, MeasurableSet E ∧ Bornology.IsBounded E ∧ B ⊆ E ∧
      ∀ κ : ℝ, 0 < κ → κ⁻¹ < 2 → ∀ z : ℂ, (κ : ℂ) * z ∈ B → z ∈ E := by
  obtain ⟨R, hR⟩ := hBb.exists_norm_le
  refine ⟨Metric.closedBall 0 (2 * |R|), Metric.isClosed_closedBall.measurableSet,
    Metric.isBounded_closedBall, fun z hz ↦ ?_, fun κ h0 h2 z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff]
    linarith [(hR z hz).trans (le_abs_self R), abs_nonneg R]
  · rw [mem_closedBall_zero_iff]
    have h3 := (hR _ hz).trans (le_abs_self R)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at h3
    calc ‖z‖ = κ⁻¹ * (κ * ‖z‖) := by rw [inv_mul_cancel_left₀ h0.ne']
      _ ≤ 2 * |R| := by gcongr

/-- **Source 730-742.** Let `P` be the law of a locally finite configuration whose factorial moment
measures have locally integrable densities `r k`, `k ≥ 1`, and let `κ_j → 1`. Then the laws of the
configurations multiplied by `κ_j` converge to `P` in total variation on every bounded Borel set.
No bound on the densities and no continuity is assumed. -/
theorem convergesLocallyInTV_dilate [IsProbabilityMeasure P] (hr : HasMomentDensities P r)
    (hri : ∀ k, 1 ≤ k → LocallyIntegrable (r k) (Measure.pi fun _ ↦ area)) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) : ConvergesLocallyInTV (fun j ↦ P.map (dilate (κ j))) P := by
  intro B hB hBb
  obtain ⟨E, hE, hEb, hBE, hκE⟩ := exists_window hBb
  obtain ⟨f, hf, hf0, hfE⟩ := exists_densities hE hEb hr hri
  have hs : ∑' k, ∫⁻ z, ‖f k z‖ₑ ∂(Measure.pi fun _ ↦ area) ≠ ∞ := by
    have h1 := hfE univ .univ
    simp only [mem_univ, ofPred_true, Measure.restrict_univ] at h1
    have h2 (k : ℕ) (z : Fin k → ℂ) : ‖f k z‖ₑ = ENNReal.ofReal (f k z) :=
      Real.eNorm_eq_ofReal (hf0 k z)
    simp_rw [h2]
    rw [← h1]
    exact measure_ne_top _ _
  have h1 := tendsto_tsum_dilFun hf hs hκ
  have h2 := h1.add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_scale hκ] with j ⟨h3, _, h4⟩
  exact (etvDist_restrict_dilate_le P hB hE h3.ne' hBE (hκE _ h3 h4)).trans
    (etvDist_dilate_le hf hfE h3.ne')

/-- **Source 730-742**, for a sequence: if `P_j → P` in total variation on every bounded Borel set
and `κ_j → 1`, the laws of the configurations multiplied by `κ_j` have the same limit `P`. -/
theorem ConvergesLocallyInTV.dilate {Pn : ℕ → Measure (PointMeasure ℂ)} [IsProbabilityMeasure P]
    (h : ConvergesLocallyInTV Pn P) (hr : HasMomentDensities P r)
    (hri : ∀ k, 1 ≤ k → LocallyIntegrable (r k) (Measure.pi fun _ ↦ area)) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) :
    ConvergesLocallyInTV (fun j ↦ (Pn j).map (Processes.dilate (κ j))) P := by
  intro B hB hBb
  obtain ⟨E, hE, hEb, hBE, hκE⟩ := exists_window hBb
  have h1 := (h E hE hEb).add (convergesLocallyInTV_dilate hr hri hκ B hB hBb)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_scale hκ] with j ⟨h3, _, h4⟩
  refine (etvDist_triangle _ ((P.map (Processes.dilate (κ j))).map fun ξ ↦ ξ.restrict B) _).trans ?_
  gcongr
  have hrB := PointMeasure.measurable_restrict hB
  have hrE := PointMeasure.measurable_restrict hE
  have hd := measurable_dilate (κ j)
  have h5 (Q : Measure (PointMeasure ℂ)) :
      (Q.map (Processes.dilate (κ j))).map (fun ξ ↦ ξ.restrict B) =
        (Q.map fun ξ ↦ ξ.restrict E).map fun ξ ↦ (Processes.dilate (κ j) ξ).restrict B := by
    have h6 : Measurable fun ξ ↦ (Processes.dilate (κ j) ξ).restrict B := hrB.comp hd
    rw [Measure.map_map hrB hd, Measure.map_map h6 hrE]
    congr 1
    funext ξ
    exact (restrict_dilate_restrict h3.ne' hB (hκE _ h3 h4) ξ).symm
  rw [h5, h5]
  exact etvDist_map_le _ _ (hrB.comp hd)

end AKMW.Processes

end
