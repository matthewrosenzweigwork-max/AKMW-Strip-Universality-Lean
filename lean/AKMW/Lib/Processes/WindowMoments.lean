module

public import AKMW.Lib.Processes.WindowLimit
public import AKMW.Lib.Processes.MomentLimit
public import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Factorial moments of the limit in a window

The factorial count moments of the approximating processes are integrals of the correlation
densities. The bounds `C^k` give uniform exponential moments of the number of points in a window, so
the factorial count moments pass to the limit.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {P : Measure (PointMeasure ℂ)} {ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

/-- Factorial count moments are integrals of the correlation densities. -/
theorem HasDensities.lintegral_factorialCountMoment (h : HasDensities P ρ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {n : ℕ} {B : κ → Set ℂ} (hB : ∀ j, MeasurableSet (B j))
    (hd : Pairwise (Disjoint on B)) (c : Fin n → κ) :
    ∫⁻ ξ, ξ.factorialCountMoment B c ∂P =
      ∫⁻ z in univ.pi fun i ↦ B (c i), ENNReal.ofReal (ρ n z) ∂Measure.pi fun _ ↦ area := by
  obtain ⟨N, G, hG, rfl, hF⟩ := h.exists_law
  have hs : MeasurableSet (univ.pi fun i ↦ B (c i)) := MeasurableSet.univ_pi fun i ↦ hB (c i)
  rw [lintegral_map (PointMeasure.measurable_factorialCountMoment hB c)
    PointMeasure.measurable_ofTuple]
  simp_rw [PointMeasure.factorialCountMoment_ofTuple hB hd c]
  rw [hF n _ (measurable_one.indicator hs), ← lintegral_indicator hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ univ.pi fun i ↦ B (c i) <;> simp [hz]

/-- Factorial count moments are bounded by powers of the number of points in a larger window. -/
theorem factorialCountMoment_le {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} {B : κ → Set ℂ}
    (c : Fin n → κ) {E : Set ℂ} (hEb : Bornology.IsBounded E) (hBE : ∀ j, B j ⊆ E)
    (ξ : PointMeasure ℂ) :
    ξ.factorialCountMoment B c ≤ (((ξ.count E).toNat ^ n : ℕ) : ℝ≥0∞) := by
  rw [PointMeasure.factorialCountMoment_def, ← Nat.cast_prod, Nat.cast_le]
  have h1 (j : κ) : (ξ.count (B j)).toNat ≤ (ξ.count E).toNat :=
    ENat.toNat_le_toNat (ξ.count_mono (hBE j)) (ξ.count_lt_top hEb.isCompact_closure).ne
  have h2 : n = ∑ j, (Finset.univ.filter fun i ↦ c i = j).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
    simpa using this
  calc ∏ j, (ξ.count (B j)).toNat.descFactorial (Finset.univ.filter fun i ↦ c i = j).card
      ≤ ∏ j, (ξ.count E).toNat ^ (Finset.univ.filter fun i ↦ c i = j).card :=
        Finset.prod_le_prod fun j _ ↦
          (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (h1 j) _)
    _ = (ξ.count E).toNat ^ n := by rw [Finset.prod_pow_eq_pow_sum, ← h2]

/-- `a^k ≤ k! 3^a`. -/
theorem pow_le_factorial_mul (a k : ℕ) : a ^ k ≤ k.factorial * 3 ^ a := by
  have h1 := Real.pow_div_factorial_le_exp (a : ℝ) (Nat.cast_nonneg a) k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp a ≤ 3 ^ a := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le a
  have h3 : (a : ℝ) ^ k ≤ k.factorial * 3 ^ a := by
    calc (a : ℝ) ^ k ≤ Real.exp a * k.factorial := h1
      _ ≤ 3 ^ a * k.factorial := by gcongr
      _ = _ := mul_comm _ _
  exact_mod_cast h3

/-- Exponential moments of the number of points in a window. -/
theorem HasDensities.lintegral_three_pow_le (h : HasDensities P ρ) {E : Set ℂ}
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k : ℕ, ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
      |ρ k z| ≤ C ^ k) :
    ∫⁻ ξ, 3 ^ (ξ.count E).toNat ∂P ≤
      ∑' k : ℕ, ENNReal.ofReal ((2 * C * area.real E) ^ k / k.factorial) := by
  have hmom (k : ℕ) : ∫⁻ ξ, ((ξ.count E).toNat.descFactorial k : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (C ^ k * area.real E ^ k) := by
    have h1 := h.lintegral_factorialCountMoment (κ := Unit) (B := fun _ ↦ E) (n := k)
      (fun _ ↦ hE) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) fun _ ↦ ()
    simp_rw [PointMeasure.factorialCountMoment_const, Fintype.card_fin] at h1
    rw [h1]
    calc ∫⁻ z in univ.pi fun _ ↦ E, ENNReal.ofReal (ρ k z) ∂(Measure.pi fun _ : Fin k ↦ area)
        ≤ ∫⁻ _ in univ.pi fun _ ↦ E, ENNReal.ofReal (C ^ k) ∂(Measure.pi fun _ : Fin k ↦ area) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hC k] with z hz
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hz)
      _ = _ := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), ← measureReal_window,
            ofReal_measureReal (window_ne_top hEb k)]
  have h3 (ξ : PointMeasure ℂ) : (3 : ℝ≥0∞) ^ (ξ.count E).toNat =
      ∑' k, ((ξ.count E).toNat.descFactorial k : ℝ≥0∞) * (2 ^ k / k.factorial) := by
    rw [← ENNReal.one_add_pow_eq_tsum_descFactorial, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
  have hmeas (k : ℕ) : Measurable fun ξ : PointMeasure ℂ ↦
      ((ξ.count E).toNat.descFactorial k : ℝ≥0∞) :=
    PointMeasure.measurable_comp_toNat_count hE fun a ↦ (a.descFactorial k : ℝ≥0∞)
  simp_rw [h3]
  rw [lintegral_tsum fun k ↦ ((hmeas k).mul_const _).aemeasurable]
  refine tsum_le_tsum fun k ↦ ?_
  rw [lintegral_mul_const _ (hmeas k)]
  calc _ ≤ ENNReal.ofReal (C ^ k * area.real E ^ k) * (2 ^ k / k.factorial) := by gcongr; exact hmom k
    _ = _ := by
        have h4 : (2 : ℝ≥0∞) ^ k / k.factorial = ENNReal.ofReal (2 ^ k / k.factorial) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        have ha : 0 ≤ area.real E := measureReal_nonneg
        rw [h4, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, mul_pow]
        ring

/-- Second moments of factorial count moments. -/
theorem HasDensities.lintegral_factorialCountMoment_sq_le (h : HasDensities P ρ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] {n : ℕ} {B : κ → Set ℂ} (c : Fin n → κ) {E : Set ℂ}
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (hBE : ∀ j, B j ⊆ E) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k : ℕ, ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
      |ρ k z| ≤ C ^ k) :
    ∫⁻ ξ, ξ.factorialCountMoment B c ^ 2 ∂P ≤ ((n * 2).factorial : ℝ≥0∞) *
      ∑' k : ℕ, ENNReal.ofReal ((2 * C * area.real E) ^ k / k.factorial) := by
  refine le_trans ?_ (mul_le_mul_right (h.lintegral_three_pow_le hE hEb hC0 hC) _)
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ ↦ ?_
  calc ξ.factorialCountMoment B c ^ 2 ≤ (((ξ.count E).toNat ^ n : ℕ) : ℝ≥0∞) ^ 2 := by
        gcongr; exact factorialCountMoment_le c hEb hBE ξ
    _ = (((ξ.count E).toNat ^ (n * 2) : ℕ) : ℝ≥0∞) := by rw [pow_mul]; push_cast; rfl
    _ ≤ (((n * 2).factorial * 3 ^ (ξ.count E).toNat : ℕ) : ℝ≥0∞) := by
        exact_mod_cast pow_le_factorial_mul _ _
    _ = _ := by push_cast; rfl

/-- Integrals of positive parts converge under `L¹` convergence. -/
theorem tendsto_lintegral_ofReal {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : ℕ → X → ℝ}
    {g : X → ℝ} (hf : ∀ᶠ j in atTop, Measurable (f j)) (hg : Measurable g)
    (hgi : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ∞)
    (h : Tendsto (fun j ↦ ∫⁻ x, ‖f j x - g x‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ x, ENNReal.ofReal (f j x) ∂ν) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂ν)) := by
  have hle (a b : ℝ) : ENNReal.ofReal a ≤ ENNReal.ofReal b + ‖a - b‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [le_abs_self (a - b)]
  have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ x, ENNReal.ofReal (g x) ∂ν)) h
    (Or.inl hgi)
  have h2 := (tendsto_const_nhds (x := ∫⁻ x, ENNReal.ofReal (g x) ∂ν)).add h
  rw [tsub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hf] with j hj
    rw [tsub_le_iff_right, ← lintegral_add_left hj.ennreal_ofReal]
    refine lintegral_mono fun x ↦ (hle (g x) (f j x)).trans_eq ?_
    rw [eNorm_sub_rev]
  · filter_upwards with j
    rw [← lintegral_add_left hg.ennreal_ofReal]
    exact lintegral_mono fun x ↦ hle _ _

end AKMW.Processes

end
