module

public import AKMW.Lib.Processes.WindowLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Janossy densities as alternating series (paper 1650-1663)

For densities `ρ` with `|ρ_k| ≤ C^k` almost everywhere on `E^k`, the series
`j_k(z) = ∑_l (-1)^l / l! ∫_{E^l} ρ_{k+l}(z, u) du` converges absolutely for almost every
`z ∈ E^k`, and it may be integrated term by term.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

/-- Area measure on the window `E^k`. -/
abbrev windowMeasure (E : Set ℂ) (k : ℕ) : Measure (Fin k → ℂ) :=
  Measure.pi fun _ ↦ area.restrict E

theorem restrict_pi_eq (E : Set ℂ) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E) = windowMeasure E k :=
  Measure.restrict_pi_pi _ _

/-- The term `(-1)^l / l! ∫_{E^l} ρ_{k+l}(z, u) du` of the series (1654-1658). -/
def janossyTerm (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ) (k l : ℕ) (z : Fin k → ℂ) : ℝ :=
  (-1) ^ l / l.factorial * ∫ u, ρ (k + l) (Fin.append z u) ∂windowMeasure E l

/-- The alternating series (1654-1658) for the Janossy density of exactly `k` points in `E`. -/
def janossy (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ) (k : ℕ) (z : Fin k → ℂ) : ℝ :=
  ∑' l, janossyTerm ρ E k l z

/-- Measurable densities bounded by `C^k` almost everywhere on `E^k`. -/
structure WindowBound (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  measurable (k : ℕ) : Measurable (ρ k)
  bound (k : ℕ) : ∀ᵐ z ∂windowMeasure E k, |ρ k z| ≤ C ^ k

theorem measurable_append (k l : ℕ) :
    Measurable fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦ Fin.append p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply i).comp measurable_snd

variable {ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E : Set ℂ} {C : ℝ}

section Finite

variable [IsFiniteMeasure (area.restrict E)]

/-- Joining tuples preserves area on windows. -/
theorem measurePreserving_append (E : Set ℂ) [IsFiniteMeasure (area.restrict E)] (k l : ℕ) :
    MeasurePreserving (fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦ Fin.append p.1 p.2)
      ((windowMeasure E k).prod (windowMeasure E l)) (windowMeasure E (k + l)) := by
  refine ⟨measurable_append k l, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_append k l) (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦ Fin.append p.1 p.2) ⁻¹' univ.pi s =
      (univ.pi fun i ↦ s (Fin.castAdd l i)) ×ˢ univ.pi fun i ↦ s (Fin.natAdd k i) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, Fin.forall_fin_add, Fin.append_left,
      Fin.append_right]
  rw [h1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

theorem windowMeasure_real_univ (E : Set ℂ) [IsFiniteMeasure (area.restrict E)] (k : ℕ) :
    (windowMeasure E k).real univ = (area.real E) ^ k := by
  rw [measureReal_def, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, Measure.restrict_apply_univ, measureReal_def]

/-- Almost every section of the densities is bounded. -/
theorem WindowBound.ae_append (h : WindowBound ρ E C) (k l : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, ∀ᵐ u ∂windowMeasure E l,
      |ρ (k + l) (Fin.append z u)| ≤ C ^ (k + l) :=
  Measure.ae_ae_of_ae_prod
    ((measurePreserving_append E k l).quasiMeasurePreserving.ae (h.bound (k + l)))

theorem WindowBound.integrable (h : WindowBound ρ E C) (k : ℕ) :
    Integrable (ρ k) (windowMeasure E k) :=
  Integrable.of_bound (h.measurable k).aestronglyMeasurable (C ^ k) (h.bound k)

omit [IsFiniteMeasure (area.restrict E)] in
theorem WindowBound.measurable_term (h : WindowBound ρ E C) (k l : ℕ) :
    Measurable (janossyTerm ρ E k l) := by
  have h1 : StronglyMeasurable fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦
      ρ (k + l) (Fin.append p.1 p.2) :=
    ((h.measurable _).comp (measurable_append k l)).stronglyMeasurable
  exact h1.integral_prod_right'.measurable.const_mul _

/-- Bound for the terms of the series. -/
theorem WindowBound.abs_term_le (h : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, ∀ l,
      |janossyTerm ρ E k l z| ≤ C ^ k * ((C * area.real E) ^ l / l.factorial) := by
  refine ae_all_iff.2 fun l ↦ ?_
  filter_upwards [h.ae_append k l] with z hz
  have h1 := norm_integral_le_of_norm_le_const (μ := windowMeasure E l) (C := C ^ (k + l))
    (f := fun u ↦ ρ (k + l) (Fin.append z u)) hz
  rw [windowMeasure_real_univ, Real.norm_eq_abs] at h1
  rw [janossyTerm, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  calc 1 / (l.factorial : ℝ) * |∫ u, ρ (k + l) (Fin.append z u) ∂windowMeasure E l|
      ≤ 1 / (l.factorial : ℝ) * (C ^ (k + l) * area.real E ^ l) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

theorem summable_bound (C a : ℝ) (k : ℕ) :
    Summable fun l : ℕ ↦ C ^ k * ((C * a) ^ l / l.factorial) :=
  (Real.summable_pow_div_factorial _).mul_left _

/-- Source 1654-1658: the series converges absolutely almost everywhere on `E^k`. -/
theorem WindowBound.summable_janossyTerm (h : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, Summable fun l ↦ |janossyTerm ρ E k l z| := by
  filter_upwards [h.abs_term_le k] with z hz
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hz (summable_bound C _ k)

theorem WindowBound.hasSum_janossy (h : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, HasSum (fun l ↦ janossyTerm ρ E k l z) (janossy ρ E k z) := by
  filter_upwards [h.summable_janossyTerm k] with z hz using (summable_abs_iff.1 hz).hasSum

theorem WindowBound.aestronglyMeasurable_janossy (h : WindowBound ρ E C) (k : ℕ) :
    AEStronglyMeasurable (janossy ρ E k) (windowMeasure E k) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n z ↦ ∑ l ∈ Finset.range n, janossyTerm ρ E k l z) (fun n ↦ ?_) ?_
  · exact (Finset.measurable_fun_sum _ fun l _ ↦ h.measurable_term k l).aestronglyMeasurable
  · filter_upwards [h.hasSum_janossy k] with z hz using hz.tendsto_sum_nat

/-- `|j_k| ≤ C^k e^{C |E|}` almost everywhere on `E^k`. -/
theorem WindowBound.abs_janossy_le (h : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, |janossy ρ E k z| ≤ C ^ k * Real.exp (C * area.real E) := by
  filter_upwards [h.abs_term_le k] with z hz
  have h1 : HasSum (fun l : ℕ ↦ C ^ k * ((C * area.real E) ^ l / l.factorial))
      (C ^ k * Real.exp (C * area.real E)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (C * area.real E)).mul_left _
  exact tsum_of_norm_bounded h1 fun l ↦ (Real.norm_eq_abs _).trans_le (hz l)

theorem WindowBound.integrable_janossy (h : WindowBound ρ E C) (k : ℕ) :
    Integrable (janossy ρ E k) (windowMeasure E k) :=
  Integrable.of_bound (h.aestronglyMeasurable_janossy k) _ (h.abs_janossy_le k)

/-- Integration of the series term by term against a bounded function on `E^k`. -/
theorem WindowBound.hasSum_integral_mul_janossy (h : WindowBound ρ E C) (k : ℕ)
    {F : (Fin k → ℂ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ z, |F z| ≤ B) :
    HasSum (fun l : ℕ ↦ (-1) ^ l / l.factorial * ∫ y, ρ (k + l) y *
        F (fun i ↦ y (Fin.castAdd l i)) ∂windowMeasure E (k + l))
      (∫ z, F z * janossy ρ E k z ∂windowMeasure E k) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hterm (l : ℕ) : ∀ᵐ z ∂windowMeasure E k, ‖F z * janossyTerm ρ E k l z‖ ≤
      B * (C ^ k * ((C * area.real E) ^ l / l.factorial)) := by
    filter_upwards [h.abs_term_le k] with z hz
    rw [norm_mul]
    exact mul_le_mul (hB z) (hz l) (norm_nonneg _) hB0
  have hint (l : ℕ) : Integrable (fun z ↦ F z * janossyTerm ρ E k l z) (windowMeasure E k) :=
    Integrable.of_bound (hF.mul (h.measurable_term k l)).aestronglyMeasurable _ (hterm l)
  have hsum : Summable fun l ↦ ∫ z, ‖F z * janossyTerm ρ E k l z‖ ∂windowMeasure E k := by
    refine Summable.of_nonneg_of_le (fun l ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (((summable_bound C (area.real E) k).mul_left B).mul_right ((area.real E) ^ k))
    have h1 := norm_integral_le_of_norm_le_const (μ := windowMeasure E k)
      (f := fun z ↦ ‖F z * janossyTerm ρ E k l z‖) (by simpa using hterm l)
    rw [windowMeasure_real_univ] at h1
    exact (le_abs_self _).trans h1
  have h2 := hasSum_integral_of_summable_integral_norm hint hsum
  simp_rw [tsum_mul_left] at h2
  refine h2.congr_fun fun l ↦ ?_
  -- Fubini
  have hm : Measurable fun y : Fin (k + l) → ℂ ↦
      ρ (k + l) y * F (fun i ↦ y (Fin.castAdd l i)) :=
    (h.measurable _).mul (hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _))
  have hi : Integrable (fun y : Fin (k + l) → ℂ ↦
      ρ (k + l) y * F (fun i ↦ y (Fin.castAdd l i))) (windowMeasure E (k + l)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (C ^ (k + l) * B) ?_
    filter_upwards [h.bound (k + l)] with y hy
    rw [norm_mul]
    exact mul_le_mul hy (hB _) (norm_nonneg _) (pow_nonneg h.nonneg _)
  have hmp := measurePreserving_append E k l
  have hi' := (hmp.integrable_comp hm.aestronglyMeasurable).2 hi
  have h3 := integral_map (μ := (windowMeasure E k).prod (windowMeasure E l))
    hmp.measurable.aemeasurable (f := fun y ↦ ρ (k + l) y * F (fun i ↦ y (Fin.castAdd l i)))
    hm.aestronglyMeasurable
  rw [hmp.map_eq] at h3
  rw [h3]
  refine (congrArg (fun t ↦ (-1 : ℝ) ^ l / l.factorial * t) (integral_prod _ hi')).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [Function.comp_apply, Fin.append_left, janossyTerm]
  rw [integral_mul_const]
  ring

end Finite

end AKMW.Processes

end
