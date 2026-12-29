module

public import AKMW.Lib.Processes.Expansion
public import AKMW.Lib.Processes.SetwiseLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Convergence of the configurations in a bounded window

If the correlation densities converge in `L¹` on every bounded window and satisfy bounds of the
form `C^k`, then the laws of the configurations in a bounded window converge uniformly over all
measurable sets of configurations.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

/-- The hypotheses of the abstract limit theorem: laws of finite configurations whose correlation
densities `ρ j k` converge to `r k` in `L¹` on bounded windows, with bounds `C^k`. -/
structure DensityLimit (P : ℕ → Measure (PointMeasure ℂ)) (ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ)
    (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ) : Prop where
  /-- Eventually `P j` is the law of a finite configuration with densities `ρ j`. -/
  hasDensities : ∀ᶠ j in atTop, HasDensities (P j) (ρ j)
  /-- The limit densities are measurable. -/
  measurable (k : ℕ) : Measurable (r k)
  /-- Bounds of the form `C^k` on bounded windows. -/
  bound (E : Set ℂ) (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ j in atTop, ∀ k : ℕ, ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
      |ρ j k z| ≤ C ^ k) ∧
    ∀ k : ℕ, ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
      |r k z| ≤ C ^ k
  /-- Convergence in `L¹` on bounded windows. -/
  tendsto (k : ℕ) (E : Set ℂ) (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) :
    Tendsto (fun j ↦ ∫⁻ z in univ.pi fun _ ↦ E, ‖ρ j k z - r k z‖ₑ ∂Measure.pi fun _ ↦ area)
      atTop (𝓝 0)

/-- The product window has finite measure `|E|^m`. -/
theorem measureReal_window (E : Set ℂ) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ area).real (univ.pi fun _ ↦ E) = (area.real E) ^ m := by
  rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, measureReal_def]

theorem window_ne_top {E : Set ℂ} (hEb : Bornology.IsBounded E) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ area) (univ.pi fun _ ↦ E) ≠ ∞ := by
  rw [Measure.pi_pi]
  exact ENNReal.prod_ne_top fun _ _ ↦ (area_lt_top hEb).ne

variable {P : ℕ → Measure (PointMeasure ℂ)} {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ}
  {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

/-- A function bounded almost everywhere on a window is integrable there. -/
theorem integrableOn_window {m : ℕ} {f : (Fin m → ℂ) → ℝ} (hf : Measurable f) {E : Set ℂ}
    (hEb : Bornology.IsBounded E) {C : ℝ}
    (hC : ∀ᵐ z ∂(Measure.pi fun _ : Fin m ↦ area).restrict (univ.pi fun _ ↦ E), |f z| ≤ C) :
    IntegrableOn f (univ.pi fun _ ↦ E) (Measure.pi fun _ : Fin m ↦ area) := by
  have : IsFiniteMeasure ((Measure.pi fun _ : Fin m ↦ area).restrict (univ.pi fun _ ↦ E)) :=
    isFiniteMeasure_restrict.2 (window_ne_top hEb m)
  exact Integrable.of_bound hf.aestronglyMeasurable C hC

/-- The difference of the `m`-th terms is bounded by the `L¹` distance of the densities. -/
theorem abs_term_sub_le {f g : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E : Set ℂ} {m : ℕ}
    (hf : IntegrableOn (f m) (univ.pi fun _ ↦ E) (Measure.pi fun _ : Fin m ↦ area))
    (hg : IntegrableOn (g m) (univ.pi fun _ ↦ E) (Measure.pi fun _ : Fin m ↦ area))
    {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) :
    |term f E A m - term g E A m| ≤ (m.factorial : ℝ)⁻¹ *
      (2 ^ m * ∫ z in univ.pi fun _ ↦ E, |f m z - g m z| ∂Measure.pi fun _ ↦ area) := by
  have hm := measurable_cmob hA m
  have hb (z : Fin m → ℂ) : ‖cmob A m z‖ ≤ 2 ^ m := abs_cmob_le A m z
  have hf' := hf.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb)
  have hg' := hg.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [term, term, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹),
    ← integral_sub hf' hg', ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (hf'.sub hg').abs ((hf.sub hg).abs.const_mul _) fun z ↦ ?_
  beta_reduce
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cmob_le A m z) (abs_nonneg _)

/-- The laws of the configurations in a bounded window converge uniformly over all measurable
sets of configurations. -/
theorem DensityLimit.exists_uniform (h : DensityLimit P ρ r) {E : Set ℂ} (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ A : Set (PointMeasure ℂ),
      MeasurableSet A →
        |((P j).map fun ξ ↦ ξ.restrict E).real A - ∑' m, term r E A m| ≤ δ j := by
  obtain ⟨C, hC0, hCρ, hCr⟩ := h.bound E hE hEb
  set a := area.real E with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  set I : ℕ → ℕ → ℝ := fun j m ↦
    ∫ z in univ.pi fun _ ↦ E, |ρ j m z - r m z| ∂Measure.pi fun _ : Fin m ↦ area with hI
  set D : ℕ → ℕ → ℝ := fun j m ↦ (m.factorial : ℝ)⁻¹ * (2 ^ m * I j m) with hD
  have hI0 (j m : ℕ) : 0 ≤ I j m := integral_nonneg fun _ ↦ abs_nonneg _
  have hD0 (j m : ℕ) : 0 ≤ D j m := by have := hI0 j m; positivity
  have hrI (m : ℕ) := integrableOn_window (h.measurable m) hEb (hCr m)
  have hsum (c : ℝ) : Summable fun m : ℕ ↦ c * ((2 * C * a) ^ m / m.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left c
  -- a function bounded by `c C^m` contributes at most `c (2 C a)^m / m!`
  have hbd {c : ℝ} {m : ℕ} {f : (Fin m → ℂ) → ℝ}
      (hf : IntegrableOn f (univ.pi fun _ ↦ E) (Measure.pi fun _ : Fin m ↦ area))
      (hfc : ∀ᵐ z ∂(Measure.pi fun _ : Fin m ↦ area).restrict (univ.pi fun _ ↦ E),
        |f z| ≤ c * C ^ m) :
      (m.factorial : ℝ)⁻¹ * (2 ^ m *
        ∫ z in univ.pi fun _ ↦ E, |f z| ∂Measure.pi fun _ : Fin m ↦ area) ≤
          c * ((2 * C * a) ^ m / m.factorial) := by
    have h1 : ∫ z in univ.pi fun _ ↦ E, |f z| ∂(Measure.pi fun _ : Fin m ↦ area) ≤
        a ^ m * (c * C ^ m) := by
      refine (integral_mono_ae hf.abs (integrableOn_const (window_ne_top hEb m)) hfc).trans ?_
      rw [setIntegral_const, measureReal_window, smul_eq_mul]
    calc _ ≤ (m.factorial : ℝ)⁻¹ * (2 ^ m * (a ^ m * (c * C ^ m))) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  refine ⟨fun j ↦ ∑' m, D j m, ?_, ?_⟩
  · have hlim (m : ℕ) : Tendsto (fun j ↦ D j m) atTop (𝓝 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tendsto m E hE hEb)
      have h2 : Tendsto (fun j ↦ I j m) atTop (𝓝 0) := by
        refine h1.congr' ?_
        filter_upwards [h.hasDensities] with j hj
        rw [Function.comp_apply, hI]
        have h3 := integral_norm_eq_lintegral_eNorm
          (μ := (Measure.pi fun _ : Fin m ↦ area).restrict (univ.pi fun _ ↦ E))
          ((hj.measurable m).sub (h.measurable m)).aestronglyMeasurable
        simp only [Pi.sub_apply, Real.norm_eq_abs] at h3
        exact h3.symm
      have h4 := (h2.const_mul (2 ^ m : ℝ)).const_mul (m.factorial : ℝ)⁻¹
      simpa using h4
    have h5 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := D) (g := fun _ ↦ (0 : ℝ))
      (hsum 2) hlim ?_
    · simpa using h5
    · filter_upwards [h.hasDensities, hCρ] with j hj hjC m
      rw [Real.norm_of_nonneg (hD0 j m)]
      refine hbd ((hj.integrable m).integrableOn.sub (hrI m)) ?_
      filter_upwards [hjC m, hCr m] with z h1 h2
      calc |ρ j m z - r m z| ≤ |ρ j m z| + |r m z| := abs_sub _ _
        _ ≤ C ^ m + C ^ m := add_le_add h1 h2
        _ = 2 * C ^ m := by ring
  · filter_upwards [h.hasDensities, hCρ] with j hj hjC A hA
    have hs1 := hj.hasSum_term hE hA
    have hle (m : ℕ) : |term (ρ j) E A m - term r E A m| ≤ D j m :=
      abs_term_sub_le (hj.integrable m).integrableOn (hrI m) hA
    have hDs : Summable (D j) := by
      refine Summable.of_nonneg_of_le (hD0 j) (fun m ↦ ?_) (hsum 2)
      refine hbd ((hj.integrable m).integrableOn.sub (hrI m)) ?_
      filter_upwards [hjC m, hCr m] with z h1 h2
      calc |ρ j m z - r m z| ≤ |ρ j m z| + |r m z| := abs_sub _ _
        _ ≤ C ^ m + C ^ m := add_le_add h1 h2
        _ = 2 * C ^ m := by ring
    have hd : Summable fun m ↦ term (ρ j) E A m - term r E A m :=
      Summable.of_norm_bounded hDs hle
    have hs2 : Summable (term r E A) := by
      have := hs1.summable.sub hd
      simpa using this
    rw [← hs1.tsum_eq, ← hs1.summable.tsum_sub hs2]
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hDs.hasSum fun m ↦ (Real.norm_eq_abs _).trans_le (hle m)

/-- The law of the limit process in a bounded window. -/
theorem DensityLimit.exists_window_law (h : DensityLimit P ρ r) {E : Set ℂ} (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    ∃ Q : Measure (PointMeasure ℂ), IsProbabilityMeasure Q ∧
      (∀ A, MeasurableSet A → Q.real A = ∑' m, term r E A m) ∧
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ A : Set (PointMeasure ℂ),
        MeasurableSet A → |((P j).map fun ξ ↦ ξ.restrict E).real A - Q.real A| ≤ δ j := by
  obtain ⟨δ, hδ, hu⟩ := h.exists_uniform hE hEb
  have hprob : ∀ᶠ j in atTop, IsProbabilityMeasure ((P j).map fun ξ ↦ ξ.restrict E) := by
    filter_upwards [h.hasDensities] with j hj
    have := hj.isProbabilityMeasure
    infer_instance
  obtain ⟨Q, hQ, hQL⟩ := exists_measure_of_uniform_limit hprob hδ hu
  refine ⟨Q, hQ, hQL, δ, hδ, ?_⟩
  filter_upwards [hu] with j hj A hA
  rw [hQL A hA]
  exact hj A hA

end AKMW.Processes

end
