module

public import AKMW.Lib.Growth.Oscillation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The averages grow logarithmically (paper 1206-1213)

The comparison of nested discs is applied at the radii `2^j δ`, `0 ≤ j ≤ k`, about each center.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Growth

variable {v : ℂ → ℝ} {K : ℝ≥0} {E : ℝ}

/-- The averages over concentric discs with radii `δ` and `2^k δ`. -/
theorem abs_average_dyadic_sub_le (hv : LipschitzWith K v) (hc : HasCompactSupport v)
    (hE : ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ENNReal.ofReal E) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (k : ℕ) :
    |(⨍ y in ball z δ, v y) - ⨍ y in ball z (2 ^ k * δ), v y| ≤ k * (32 * √E) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := abs_average_sub_le hv hc hE (x := z) (y := z) (r := 2 ^ k * δ)
      (R := 2 ^ (k + 1) * δ) (by positivity) (by rw [pow_succ]; linarith)
      (ball_subset_ball (by gcongr <;> simp))
    have h2 := abs_sub_le (⨍ y in ball z δ, v y) (⨍ y in ball z (2 ^ k * δ), v y)
      (⨍ y in ball z (2 ^ (k + 1) * δ), v y)
    push_cast
    linarith

/-- (1206-1211): the average over `B_δ(z)` against the average over `B_δ(z_*)`. -/
theorem average_le_of_dyadic (hv : LipschitzWith K v) (hc : HasCompactSupport v)
    (hE : ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ENNReal.ofReal E) {δ : ℝ} (hδ : 0 < δ) {z z₀ : ℂ} {k : ℕ}
    (hk : ‖z - z₀‖ ≤ 2 ^ k * δ) :
    ⨍ y in ball z δ, v y ≤ (⨍ y in ball z₀ δ, v y) + (2 * k + 2) * (32 * √E) := by
  have h1 := abs_average_dyadic_sub_le hv hc hE hδ z k
  have h2 := abs_average_dyadic_sub_le hv hc hE hδ z₀ (k + 1)
  have h3 := abs_average_sub_le hv hc hE (x := z) (y := z₀) (r := 2 ^ k * δ)
    (R := 2 ^ (k + 1) * δ) (by positivity) (by rw [pow_succ]; linarith)
    (ball_subset_ball' (by rw [dist_eq_norm, pow_succ]; linarith))
  push_cast at h2
  rw [abs_le] at h1 h2 h3
  linarith [h1.2, h2.1, h3.2]

/-- The number of scales between `δ` and `|z - z_*|` is `O(log (2 + |z|))` (1212). -/
theorem exists_scales {δ : ℝ} (hδ : 0 < δ) (z₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ∃ k : ℕ, ‖z - z₀‖ ≤ 2 ^ k * δ ∧
      (2 * k + 2 : ℝ) ≤ C * (1 + Real.log (2 + ‖z‖)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M : ℝ := 1 + (1 + ‖z₀‖) / δ with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [show 0 ≤ (1 + ‖z₀‖) / δ by positivity]
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine ⟨4 + 2 * (1 + Real.log M) / Real.log 2, by positivity, fun z ↦ ?_⟩
  set t : ℝ := 1 + ‖z - z₀‖ / δ with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [show 0 ≤ ‖z - z₀‖ / δ by positivity]
  have hlt : 0 ≤ Real.logb 2 t := Real.logb_nonneg one_lt_two ht1
  refine ⟨⌈Real.logb 2 t⌉₊, ?_, ?_⟩
  · have h1 : t ≤ 2 ^ ⌈Real.logb 2 t⌉₊ := by
      rw [← Real.rpow_natCast]
      calc t = 2 ^ Real.logb 2 t :=
            (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    calc ‖z - z₀‖ = ‖z - z₀‖ / δ * δ := by field_simp
      _ ≤ t * δ := by gcongr; rw [ht]; linarith
      _ ≤ _ := by gcongr
  · have hz2 : (2 : ℝ) ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
    have hlz : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith)
    have h1 : t ≤ (2 + ‖z‖) * M := by
      have h2 : ‖z - z₀‖ / δ ≤ (‖z‖ + ‖z₀‖) / δ := by gcongr; exact norm_sub_le _ _
      have h3 : (2 + ‖z‖) * M = 2 + ‖z‖ + (2 + ‖z‖) * (1 + ‖z₀‖) / δ := by rw [hM]; ring
      have h4 : (‖z‖ + ‖z₀‖) / δ ≤ (2 + ‖z‖) * (1 + ‖z₀‖) / δ := by
        gcongr
        nlinarith [norm_nonneg z, norm_nonneg z₀, mul_nonneg (norm_nonneg z) (norm_nonneg z₀)]
      rw [h3, ht]
      linarith [norm_nonneg z]
    have h5 : Real.logb 2 t ≤ (Real.log (2 + ‖z‖) + Real.log M) / Real.log 2 := by
      rw [Real.logb, ← Real.log_mul (by linarith) (by linarith)]
      gcongr
    have h6 := Nat.ceil_lt_add_one hlt
    have h7 : (4 + 2 * (1 + Real.log M) / Real.log 2) * (1 + Real.log (2 + ‖z‖)) =
        4 + 2 * ((Real.log (2 + ‖z‖) + Real.log M) / Real.log 2) + (4 * Real.log (2 + ‖z‖) +
          2 * (1 + Real.log M * Real.log (2 + ‖z‖)) / Real.log 2) := by
      field_simp; ring
    have h8 : 0 ≤ 4 * Real.log (2 + ‖z‖) +
        2 * (1 + Real.log M * Real.log (2 + ‖z‖)) / Real.log 2 := by positivity
    rw [h7]
    linarith

end AKMW.Growth

end
