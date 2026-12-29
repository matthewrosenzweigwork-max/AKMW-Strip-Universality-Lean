module

public import AKMW.Lib.Examples.DeltoidRegular
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The boundary integral of the deltoid potential vanishes

For `z` inside the deltoid, by factoring `w - z` over the roots of `X³ - zX² + 1/2` and using
Fourier series.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

/-! ### The boundary integral -/

theorem exists_cubic_roots (z : ℂ) : ∃ a b c : ℂ,
    ∀ X : ℂ, X ^ 3 - z * X ^ 2 + 1 / 2 = (X - a) * (X - b) * (X - c) := by
  have hroot : ∀ p : Polynomial ℂ, p.degree ≠ 0 → ∃ a, p.eval a = 0 := fun p hp ↦
    IsAlgClosed.exists_root p hp
  obtain ⟨a, ha⟩ := hroot (Polynomial.X ^ 3 - Polynomial.C z * Polynomial.X ^ 2 +
    Polynomial.C (1 / 2)) (by
      have h : (Polynomial.X ^ 3 - Polynomial.C z * Polynomial.X ^ 2 +
          Polynomial.C (1 / 2) : Polynomial ℂ).degree = 3 := by
        compute_degree!
      rw [h]; decide)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at ha
  obtain ⟨b, hb⟩ := hroot (Polynomial.X ^ 2 + Polynomial.C (a - z) * Polynomial.X +
    Polynomial.C (a * (a - z))) (by
      have h : (Polynomial.X ^ 2 + Polynomial.C (a - z) * Polynomial.X +
          Polynomial.C (a * (a - z)) : Polynomial ℂ).degree = 2 := by
        compute_degree!
      rw [h]; decide)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hb
  refine ⟨a, b, z - a - b, fun X ↦ ?_⟩
  linear_combination ha + (X - a) * hb

theorem norm_root_lt_one {z a : ℂ} (hz : cuspF z < 0) (ha : a ^ 3 - z * a ^ 2 + 1 / 2 = 0) :
    ‖a‖ < 1 := by
  by_contra h
  rw [not_lt] at h
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h)
  have hz' : z = cuspPhi a := by
    rw [cuspPhi]
    field_simp
    linear_combination -2 * ha
  rcases h.lt_or_eq with h | h
  · exact (lt_asymm hz (hz' ▸ cuspF_cuspPhi_pos h))
  · rw [hz', cuspPhi_eq_cuspG h.symm, cuspF_cuspG_circle h.symm] at hz
    exact lt_irrefl _ hz

theorem integral_cos_int (k : ℤ) :
    ∫ t in (-π)..π, Real.cos (k * t) = if k = 0 then 2 * π else 0 := by
  split_ifs with h
  · simp [h]; ring
  · have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk, integral_cos, mul_neg,
      Real.sin_neg, Real.sin_int_mul_pi, neg_zero, sub_zero, smul_zero]

theorem integral_sin_int (k : ℤ) : ∫ t in (-π)..π, Real.sin (k * t) = 0 := by
  rcases eq_or_ne k 0 with h | h
  · simp [h]
  · have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    rw [intervalIntegral.integral_comp_mul_left Real.sin hk, integral_sin, mul_neg,
      Real.cos_neg, sub_self, smul_zero]

/-- Orthogonality of the Fourier modes against a cosine. -/
theorem integral_mode_cos (c : ℂ) (n m : ℕ) (hm : m ≠ 0) :
    ∫ t in (-π)..π, (c * circ (-t) ^ n).re * Real.cos (m * t) =
      if n = m then π * c.re else 0 := by
  have h1 : ∀ t : ℝ, (c * circ (-t) ^ n).re * Real.cos (m * t) =
      c.re / 2 * Real.cos ((((n : ℤ) - m : ℤ) : ℝ) * t) +
      c.re / 2 * Real.cos ((((n : ℤ) + m : ℤ) : ℝ) * t) +
      (c.im / 2 * Real.sin ((((n : ℤ) - m : ℤ) : ℝ) * t) +
      c.im / 2 * Real.sin ((((n : ℤ) + m : ℤ) : ℝ) * t)) := by
    intro t
    have h2 : circ (-t) ^ n = (Real.cos (n * t) : ℂ) - (Real.sin (n * t) : ℂ) * I := by
      rw [circ, ← Complex.exp_natCast_mul,
        show (n : ℂ) * (((-t : ℝ) : ℂ) * I) = ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring,
        exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have h3 : (c * circ (-t) ^ n).re = c.re * Real.cos (n * t) + c.im * Real.sin (n * t) := by
      rw [h2, mul_re, sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, ofReal_re,
        ofReal_im]
      ring
    rw [h3]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_mul, add_mul, Real.cos_sub,
      Real.cos_add, Real.sin_sub, Real.sin_add]
    ring
  have hi : ∀ (a : ℝ) (k : ℤ), IntervalIntegrable (fun t : ℝ ↦ a * Real.cos (k * t)) volume
      (-π) π := fun a k ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  have hs : ∀ (a : ℝ) (k : ℤ), IntervalIntegrable (fun t : ℝ ↦ a * Real.sin (k * t)) volume
      (-π) π := fun a k ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  simp only [h1]
  rw [intervalIntegral.integral_add ((hi _ _).add (hi _ _)) ((hs _ _).add (hs _ _)),
    intervalIntegral.integral_add (hi _ _) (hi _ _), intervalIntegral.integral_add (hs _ _) (hs _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_int, integral_sin_int]
  have h4 : (n : ℤ) + m ≠ 0 := by omega
  have h5 : (n : ℤ) - m = 0 ↔ n = m := by omega
  simp only [h4, h5, ite_false]
  split_ifs <;> ring

/-- The Fourier coefficients of a series in `e^{-it}`. -/
theorem integral_series_cos {c : ℕ → ℂ} {f : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hc : ∀ n, ‖c n‖ ≤ r ^ n) (hf : ∀ t, HasSum (fun n ↦ (c n * circ (-t) ^ n).re) (f t))
    (hfc : Continuous f) (m : ℕ) (hm : m ≠ 0) :
    ∫ t in (-π)..π, f t * Real.cos (m * t) = π * (c m).re := by
  have hb : ∀ (n : ℕ) (t : ℝ), ‖(c n * circ (-t) ^ n).re‖ ≤ r ^ n := by
    intro n t
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_circ, one_pow, mul_one]
    exact hc n
  have hcont : ∀ n : ℕ, Continuous fun t : ℝ ↦ (c n * circ (-t) ^ n).re := fun n ↦
    continuous_re.comp (continuous_const.mul ((continuous_circ.comp continuous_neg).pow n))
  have h : HasSum (fun n ↦ ∫ t in (-π)..π, (c n * circ (-t) ^ n).re * Real.cos (m * t))
      (∫ t in (-π)..π, f t * Real.cos (m * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ r ^ n)
      (fun n ↦ ((hcont n).mul (by fun_prop)).aestronglyMeasurable) (fun n ↦ .of_forall fun t _ ↦ ?_)
      (.of_forall fun _ _ ↦ summable_geometric_of_lt_one hr0 hr) intervalIntegrable_const
      (.of_forall fun t _ ↦ (hf t).mul_right _)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hb n t)
  simp only [integral_mode_cos _ _ m hm] at h
  refine h.unique ((hasSum_ite_eq m (π * (c m).re)).congr_fun fun n ↦ ?_)
  split_ifs with hn
  · rw [hn]
  · rfl

theorem integral_series_one {c : ℕ → ℂ} {f : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hc : ∀ n, ‖c n‖ ≤ r ^ n) (h0 : c 0 = 0)
    (hf : ∀ t, HasSum (fun n ↦ (c n * circ (-t) ^ n).re) (f t)) :
    ∫ t in (-π)..π, f t = 0 := by
  have hb : ∀ (n : ℕ) (t : ℝ), ‖(c n * circ (-t) ^ n).re‖ ≤ r ^ n := by
    intro n t
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_circ, one_pow, mul_one]
    exact hc n
  have hcont : ∀ n : ℕ, Continuous fun t : ℝ ↦ (c n * circ (-t) ^ n).re := fun n ↦
    continuous_re.comp (continuous_const.mul ((continuous_circ.comp continuous_neg).pow n))
  have h : HasSum (fun n ↦ ∫ t in (-π)..π, (c n * circ (-t) ^ n).re)
      (∫ t in (-π)..π, f t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ r ^ n)
      (fun n ↦ (hcont n).aestronglyMeasurable) (fun n ↦ .of_forall fun t _ ↦ hb n t)
      (.of_forall fun _ _ ↦ summable_geometric_of_lt_one hr0 hr) intervalIntegrable_const
      (.of_forall fun t _ ↦ hf t)
  have h1 : ∀ n, ∫ t in (-π)..π, (c n * circ (-t) ^ n).re = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [h0]
    have h2 : ∀ t : ℝ, (c n * circ (-t) ^ n).re = (c n).re * Real.cos (((n : ℤ) : ℝ) * t) +
        (c n).im * Real.sin (((n : ℤ) : ℝ) * t) := by
      intro t
      rw [circ, ← Complex.exp_natCast_mul,
        show (n : ℂ) * (((-t : ℝ) : ℂ) * I) = ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring,
        exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_I_im, ofReal_neg,
        neg_re, neg_im, Int.cast_natCast, I_re, I_im, mul_zero, mul_one, sub_zero, neg_zero,
        add_zero]
      ring
    simp only [h2]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int, integral_sin_int]
    simp [hn]
  simp only [h1] at h
  exact h.unique hasSum_zero

/-- The contribution of one root. -/
theorem integral_root {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ t in (-π)..π,
      ((5 / 24 * Real.cos (3 * t) - 1 / 48 * Real.cos (6 * t)) *
        (a * circ (-t) / (1 - a * circ (-t))).re -
      Real.log ‖1 - a * circ (-t)‖ *
        (1 / 2 - 5 / 8 * Real.cos (3 * t) + 1 / 8 * Real.cos (6 * t))) = 0 := by
  have hn : ∀ t : ℝ, ‖a * circ (-t)‖ < 1 := fun t ↦ by rwa [norm_mul, norm_circ, mul_one]
  have hne : ∀ t : ℝ, 1 - a * circ (-t) ≠ 0 := fun t h ↦ by
    rw [sub_eq_zero] at h
    have := hn t
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  set f : ℝ → ℝ := fun t ↦ (a * circ (-t) / (1 - a * circ (-t))).re with hfdef
  set g : ℝ → ℝ := fun t ↦ Real.log ‖1 - a * circ (-t)‖ with hgdef
  have hcirc : Continuous fun t : ℝ ↦ circ (-t) := continuous_circ.comp continuous_neg
  have hfc : Continuous f :=
    continuous_re.comp ((continuous_const.mul hcirc).div
      (continuous_const.sub (continuous_const.mul hcirc)) hne)
  have hgc : Continuous g :=
    ((continuous_const.sub (continuous_const.mul hcirc)).norm).log fun t ↦
      norm_ne_zero_iff.2 (hne t)
  set c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a ^ n with hc
  set d : ℕ → ℂ := fun n ↦ -(a ^ n / n) with hd
  have hcb : ∀ n, ‖c n‖ ≤ ‖a‖ ^ n := by
    intro n
    simp only [hc]
    split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_pow]
  have hdb : ∀ n, ‖d n‖ ≤ ‖a‖ ^ n := by
    intro n
    simp only [hd, norm_neg, norm_div, norm_pow, Complex.norm_natCast]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0)
  have hfs : ∀ t, HasSum (fun n ↦ (c n * circ (-t) ^ n).re) (f t) := by
    intro t
    have h := (hasSum_geometric_of_norm_lt_one (hn t)).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    have h1 : (1 - a * circ (-t))⁻¹ - 1 = a * circ (-t) / (1 - a * circ (-t)) := by
      rw [inv_eq_one_div, div_sub_one (hne t), sub_sub_cancel]
    rw [h1] at h
    refine (hasSum_re h).congr_fun fun n ↦ ?_
    simp only [hc]
    split_ifs with h0
    · rw [h0]; simp
    · rw [mul_pow, sub_zero]
  have hgs : ∀ t, HasSum (fun n ↦ (d n * circ (-t) ^ n).re) (g t) := by
    intro t
    have h := hasSum_re (hasSum_taylorSeries_neg_log (hn t)).neg
    rw [neg_neg, log_re] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [hd]
    rw [mul_pow, neg_mul, div_mul_eq_mul_div]
  have c0 : c 0 = 0 := by simp [hc]
  have d0 : d 0 = 0 := by simp [hd]
  have f3 := integral_series_cos (norm_nonneg a) ha hcb hfs hfc 3 three_ne_zero
  have f6 := integral_series_cos (norm_nonneg a) ha hcb hfs hfc 6 (by norm_num)
  have g0 := integral_series_one (norm_nonneg a) ha hdb d0 hgs
  have g3 := integral_series_cos (norm_nonneg a) ha hdb hgs hgc 3 three_ne_zero
  have g6 := integral_series_cos (norm_nonneg a) ha hdb hgs hgc 6 (by norm_num)
  have c3 : (c 3).re = (a ^ 3).re := by simp [hc]
  have c6 : (c 6).re = (a ^ 6).re := by simp [hc]
  have d3 : (d 3).re = -((a ^ 3).re / 3) := by
    simp only [hd, neg_re, Nat.cast_ofNat, div_ofNat_re]
  have d6 : (d 6).re = -((a ^ 6).re / 6) := by
    simp only [hd, neg_re, Nat.cast_ofNat, div_ofNat_re]
  rw [c3] at f3
  rw [c6] at f6
  rw [d3] at g3
  rw [d6] at g6
  simp only [Nat.cast_ofNat] at f3 f6 g3 g6
  have e : ∀ t : ℝ, (5 / 24 * Real.cos (3 * t) - 1 / 48 * Real.cos (6 * t)) * f t -
      g t * (1 / 2 - 5 / 8 * Real.cos (3 * t) + 1 / 8 * Real.cos (6 * t)) =
      5 / 24 * (f t * Real.cos (3 * t)) - 1 / 48 * (f t * Real.cos (6 * t)) -
      (1 / 2 * g t - 5 / 8 * (g t * Real.cos (3 * t)) + 1 / 8 * (g t * Real.cos (6 * t))) :=
    fun t ↦ by ring
  change ∫ t in (-π)..π, ((5 / 24 * Real.cos (3 * t) - 1 / 48 * Real.cos (6 * t)) * f t -
    g t * (1 / 2 - 5 / 8 * Real.cos (3 * t) + 1 / 8 * Real.cos (6 * t))) = 0
  simp only [e]
  have i1 : IntervalIntegrable (fun t ↦ 5 / 24 * (f t * Real.cos (3 * t))) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t ↦ 1 / 48 * (f t * Real.cos (6 * t))) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t ↦ 1 / 2 * g t) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun t ↦ 5 / 8 * (g t * Real.cos (3 * t))) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun t ↦ 1 / 8 * (g t * Real.cos (6 * t))) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (i1.sub i2) ((i3.sub i4).add i5),
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_add (i3.sub i4) i5,
    intervalIntegral.integral_sub i3 i4]
  simp only [intervalIntegral.integral_const_mul]
  rw [f3, f6, g0, g3, g6]
  ring

/-- The boundary integral vanishes. -/
theorem boundary_eq_zero {z : ℂ} (hz : cuspF z < 0) :
    ∫ t in (-π)..π, (formP z 0 (cuspG (circ t)) * (bdry t).re +
      formM z 0 (cuspG (circ t)) * (bdry t).im) = 0 := by
  obtain ⟨a, b, c, h⟩ := exists_cubic_roots z
  have ha : ‖a‖ < 1 := norm_root_lt_one hz (by rw [h a, sub_self, zero_mul, zero_mul])
  have hb : ‖b‖ < 1 := norm_root_lt_one hz (by rw [h b, sub_self, mul_zero, zero_mul])
  have hc : ‖c‖ < 1 := norm_root_lt_one hz (by rw [h c, sub_self, mul_zero])
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have e3 : a * b * c = -1 / 2 := by linear_combination h0
  have e2 : a * b + a * c + b * c = 0 := by linear_combination (h2 - h1) / 2
  have e1 : a + b + c = z := by linear_combination (h1 + h2) / 2 - h0
  set R : ℂ → ℝ → ℝ := fun a t ↦
    (5 / 24 * Real.cos (3 * t) - 1 / 48 * Real.cos (6 * t)) *
      (a * circ (-t) / (1 - a * circ (-t))).re -
    Real.log ‖1 - a * circ (-t)‖ *
      (1 / 2 - 5 / 8 * Real.cos (3 * t) + 1 / 8 * Real.cos (6 * t)) with hR
  have hcirc : Continuous fun t : ℝ ↦ circ (-t) := continuous_circ.comp continuous_neg
  have hne : ∀ a : ℂ, ‖a‖ < 1 → ∀ t : ℝ, 1 - a * circ (-t) ≠ 0 := by
    intro a ha t h
    rw [sub_eq_zero] at h
    have h' := congrArg norm h
    rw [norm_one, norm_mul, norm_circ, mul_one] at h'
    exact ha.ne h'.symm
  have hRc : ∀ a : ℂ, ‖a‖ < 1 → IntervalIntegrable (R a) volume (-π) π := by
    intro a ha
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.sub (Continuous.mul (by fun_prop) ?_) (Continuous.mul ?_ (by fun_prop))
    · exact continuous_re.comp ((continuous_const.mul hcirc).div
        (continuous_const.sub (continuous_const.mul hcirc)) (hne a ha))
    · exact ((continuous_const.sub (continuous_const.mul hcirc)).norm).log fun t ↦
        norm_ne_zero_iff.2 (hne a ha t)
  have key : ∀ t : ℝ, formP z 0 (cuspG (circ t)) * (bdry t).re +
      formM z 0 (cuspG (circ t)) * (bdry t).im =
      (5 / 24 * Real.cos (3 * t) - 1 / 48 * Real.cos (6 * t)) + (R a t + R b t + R c t) := by
    intro t
    set x : ℂ := circ t with hx
    set e : ℂ := circ (-t) with he
    have hxe : x * e = 1 := by
      rw [hx, he, ← conj_circ, mul_conj', norm_circ]; simp
    have hce : conj x = e := by rw [hx, he, conj_circ]
    have hec : conj e = x := by rw [← hce, conj_conj]
    set w : ℂ := cuspG x with hw
    have hwv : w = x + e ^ 2 / 2 := by rw [hw, cuspG, hce]
    have hcw : conj w = e + x ^ 2 / 2 := by
      rw [hwv]; simp [map_ofNat, hce, hec]
    have hprod : w - z = x * ((1 - a * e) * (1 - b * e) * (1 - c * e)) := by
      have h3 : (1 - a * e) * (1 - b * e) * (1 - c * e) = 1 - z * e + e ^ 3 / 2 := by
        linear_combination -e * e1 + e ^ 2 * e2 - e ^ 3 * e3
      rw [h3, hwv]
      linear_combination (z - e ^ 2 / 2) * hxe
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxe
    have hna : 1 - a * e ≠ 0 := hne a ha t
    have hnb : 1 - b * e ≠ 0 := hne b hb t
    have hnc : 1 - c * e ≠ 0 := hne c hc t
    have hwz : w - z ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero hx0 (mul_ne_zero (mul_ne_zero hna hnb) hnc)
    have hcos : ∀ n : ℕ, x ^ n + e ^ n = 2 * (Real.cos (n * t) : ℂ) := by
      intro n
      rw [hx, he, circ, circ, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ofReal_cos,
        Complex.two_cos]
      push_cast
      ring_nf
    have c3 : x ^ 3 + e ^ 3 = 2 * (Real.cos (3 * t) : ℂ) := by simpa using hcos 3
    have c6 : x ^ 6 + e ^ 6 = 2 * (Real.cos (6 * t) : ℂ) := by simpa using hcos 6
    have hV : cuspV w = 5 / 24 * Real.cos (3 * t) - 1 / 48 * Real.cos (6 * t) := by
      apply ofReal_injective
      rw [cuspV_eq]
      have h4 : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by rw [mul_conj']; push_cast; rfl
      have h5 : (((w ^ 3).re : ℝ) : ℂ) = (w ^ 3 + conj w ^ 3) / 2 := by
        rw [re_eq_add_conj, map_pow]
      have c3' : x ^ 3 + e ^ 3 = 2 * Complex.cos (3 * t) := by
        rw [c3, ofReal_cos]; push_cast; rfl
      have c6' : x ^ 6 + e ^ 6 = 2 * Complex.cos (6 * t) := by
        rw [c6, ofReal_cos]; push_cast; rfl
      push_cast at h4 h5 ⊢
      rw [h4, h5, hcw, hwv]
      linear_combination (5 / 48 : ℂ) * c3' - (1 / 96 : ℂ) * c6' +
        (3 / 8 - x * e / 8 - (x ^ 3 + e ^ 3) / 16 : ℂ) * hxe
    have hB : (conj (w - conj w ^ 2 / 2) * bdry t).im =
        1 / 2 - 5 / 8 * Real.cos (3 * t) + 1 / 8 * Real.cos (6 * t) := by
      have h4 : conj (w - conj w ^ 2 / 2) * bdry t =
          I * (1 / 2 - 5 / 8 * e ^ 3 + e ^ 6 / 8) := by
        rw [bdry, ← hx, hce, map_sub, map_div₀, map_pow, conj_conj, map_ofNat, hcw, hwv]
        linear_combination (I * (1 / 2 - 1 / 8 * e ^ 3 : ℂ) + I / 2 * (e ^ 3 - x * e)) * hxe
      have h5 : ∀ n : ℕ, (e ^ n).re = Real.cos (n * t) := by
        intro n
        rw [he, circ, ← Complex.exp_natCast_mul,
          show (n : ℂ) * (((-t : ℝ) : ℂ) * I) = ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring,
          exp_ofReal_mul_I_re, Real.cos_neg]
      rw [h4, I_mul_im, add_re, sub_re, show (5 / 8 * e ^ 3 : ℂ) = ((5 / 8 : ℝ) : ℂ) * e ^ 3 by
        push_cast; ring, re_ofReal_mul,
        show (e ^ 6 / 8 : ℂ).re = (e ^ 6).re / 8 by simp, h5, h5]
      norm_num
      ring
    have hA : (bdry t / (w - z)).im = 1 + (a * e / (1 - a * e)).re + (b * e / (1 - b * e)).re +
        (c * e / (1 - c * e)).re := by
      have h4 : bdry t / (w - z) = I * (1 + a * e / (1 - a * e) + b * e / (1 - b * e) +
          c * e / (1 - c * e)) := by
        rw [div_eq_iff hwz, hprod, bdry, ← hx, hce]
        have h5 : (1 + a * e / (1 - a * e) + b * e / (1 - b * e) + c * e / (1 - c * e)) *
            ((1 - a * e) * (1 - b * e) * (1 - c * e)) = 1 - e ^ 3 := by
          have ha' := div_mul_cancel₀ (a * e) hna
          have hb' := div_mul_cancel₀ (b * e) hnb
          have hc' := div_mul_cancel₀ (c * e) hnc
          set A := a * e / (1 - a * e)
          set B := b * e / (1 - b * e)
          set C := c * e / (1 - c * e)
          rw [show (1 + A + B + C) * ((1 - a * e) * (1 - b * e) * (1 - c * e)) =
            (1 - a * e) * (1 - b * e) * (1 - c * e) +
            (A * (1 - a * e)) * ((1 - b * e) * (1 - c * e)) +
            (B * (1 - b * e)) * ((1 - a * e) * (1 - c * e)) +
            (C * (1 - c * e)) * ((1 - a * e) * (1 - b * e)) by ring, ha', hb', hc']
          linear_combination (-e ^ 2) * e2 + 2 * e ^ 3 * e3
        linear_combination (-I * x) * h5 + I * e ^ 2 * hxe
      rw [h4, I_mul_im]
      simp only [add_re, one_re]
    have hlog : Real.log ‖w - z‖ = Real.log ‖1 - a * e‖ + Real.log ‖1 - b * e‖ +
        Real.log ‖1 - c * e‖ := by
      have hxn : ‖x‖ = 1 := norm_circ t
      rw [hprod, norm_mul, hxn, one_mul, norm_mul, norm_mul,
        Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hna) (norm_ne_zero_iff.2 hnb))
          (norm_ne_zero_iff.2 hnc),
        Real.log_mul (norm_ne_zero_iff.2 hna) (norm_ne_zero_iff.2 hnb)]
    have hnq : nq z 0 w = ‖w - z‖ ^ 2 := by
      rw [nq, Complex.sq_norm, normSq_apply, sub_re, sub_im]; ring
    have hlogq : Real.log (nq z 0 w) / 2 = Real.log ‖w - z‖ := by
      rw [hnq, Real.log_pow]; push_cast; ring
    have hsplit : formP z 0 w * (bdry t).re + formM z 0 w * (bdry t).im =
        cuspV w * (bdry t / (w - z)).im -
          Real.log ‖w - z‖ * (conj (w - conj w ^ 2 / 2) * bdry t).im := by
      have h6 : (bdry t / (w - z)).im =
          ((w.re - z.re) * (bdry t).im - (w.im - z.im) * (bdry t).re) / nq z 0 w := by
        have h7 : normSq (w - z) = nq z 0 w := by rw [hnq, Complex.sq_norm]
        rw [div_im, h7, sub_re, sub_im]
        ring
      have h8 : (conj (w - conj w ^ 2 / 2) * bdry t).im =
          (w.re - w.re ^ 2 / 2 + w.im ^ 2 / 2) * (bdry t).im -
            (w.im + w.re * w.im) * (bdry t).re := by
        have h9 : (conj w ^ 2 / 2).re = (w.re ^ 2 - w.im ^ 2) / 2 := by
          rw [div_ofNat_re, pow_two, mul_re, conj_re, conj_im]; ring
        have h10 : (conj w ^ 2 / 2).im = -(w.re * w.im) := by
          rw [div_ofNat_im, pow_two, mul_im, conj_re, conj_im]; ring
        rw [mul_im, conj_re, conj_im, sub_re, sub_im, h9, h10]
        ring
      rw [h6, h8, formP, formM, hlogq]
      ring
    rw [hsplit, hV, hA, hB, hlog]
    simp only [hR, ← he]
    ring
  simp only [key]
  have hVi : IntervalIntegrable (fun t : ℝ ↦ 5 / 24 * Real.cos (3 * t) -
      1 / 48 * Real.cos (6 * t)) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hVi (((hRc a ha).add (hRc b hb)).add (hRc c hc)),
    intervalIntegral.integral_add ((hRc a ha).add (hRc b hb)) (hRc c hc),
    intervalIntegral.integral_add (hRc a ha) (hRc b hb)]
  have hr : ∀ a : ℂ, ‖a‖ < 1 → ∫ t in (-π)..π, R a t = 0 := fun a ha ↦ integral_root ha
  rw [hr a ha, hr b hb, hr c hc]
  have i1 : IntervalIntegrable (fun t : ℝ ↦ 5 / 24 * Real.cos (3 * t)) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ ↦ 1 / 48 * Real.cos (6 * t)) volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h3 := integral_cos_int 3
  have h6 := integral_cos_int 6
  rw [if_neg (by norm_num), Int.cast_ofNat] at h3 h6
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h3, h6]
  ring

end AKMW.Examples

end
