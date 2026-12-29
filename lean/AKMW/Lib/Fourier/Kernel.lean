module

public import AKMW.Lib.Fourier.JFormula
public import AKMW.Defs.Kker
public import AKMW.Defs.Ginibre

/-!
# `K_λ` in terms of the Ginibre kernel (553-559)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞}

/-- (553-555). -/
theorem exp_div_J_one (S : Set ℝ) (z w : ℂ) (t : ℝ) :
    exp (-(z ^ 2 + conj w ^ 2) / 2) / 2 * (exp (t * (z + conj w)) / (J S 1 t : ℂ)) =
      exp (z * conj w) * gam (z + conj w - t) := by
  have hpi := Real.pi_pos
  have h1 : (Real.sqrt (Real.pi / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : (Real.sqrt (2 * Real.pi) : ℂ) = 2 * Real.sqrt (Real.pi / 2) := by
    rw [← sqrt_two_pi_half]; push_cast; ring
  rw [J_one, gam, h2]
  push_cast
  have h3 : exp (z * conj w) * exp (-(z + conj w - t) ^ 2 / 2) * exp ((t : ℂ) ^ 2 / 2) =
      exp (-(z ^ 2 + conj w ^ 2) / 2) * exp (t * (z + conj w)) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1; ring
  rw [div_mul_div_comm, ← h3, mul_inv]
  have h4 := exp_ne_zero ((t : ℂ) ^ 2 / 2)
  field_simp

/-- `L_λ(z, w) = e^{z w̄} ∫_{2I°} γ(z + w̄ - t) J_1(t) / J_λ(t) dt`. -/
theorem Lker_eq (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) : Lker S lam z w =
    exp (z * conj w) * ∫ t in freq S, gam (z + conj w - t) * ((J S 1 t / J S lam t : ℝ) : ℂ) := by
  rw [Lker, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h1 : (J S 1 t : ℂ) ≠ 0 := ofReal_ne_zero.2 (J_one_pos S t).ne'
  simp only
  rw [← mul_assoc, ← exp_div_J_one S]
  push_cast
  field_simp

theorem sqrt_exp_mul_exp (a b : ℝ) :
    Real.sqrt (Real.exp a * Real.exp b) = Real.exp ((a + b) / 2) := by
  rw [← Real.exp_add, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 1; ring

theorem exp_mul_eq_ginibre (z w : ℂ) :
    (Real.exp ((-‖z‖ ^ 2 + -‖w‖ ^ 2) / 2) : ℂ) * exp (z * conj w) = ginibre z w := by
  rw [ginibre, ofReal_exp, ← exp_add]
  congr 1
  push_cast; ring

/-- `K_λ` for `λ < ∞`. -/
theorem Kker_of_ne_top (S : Set ℝ) (h : lam ≠ ⊤) (z w : ℂ) : Kker S lam z w =
    ginibre z w * (Real.exp ((1 - lam.toReal) * (dI S z.re ^ 2 + dI S w.re ^ 2)) : ℂ) *
      ∫ t in freq S, gam (z + conj w - t) * ((J S 1 t / J S lam t : ℝ) : ℂ) := by
  rw [Kker, Lker_eq, mLim_of_ne_top S h, mLim_of_ne_top S h, sqrt_exp_mul_exp,
    ← exp_mul_eq_ginibre]
  have : (-‖z‖ ^ 2 + 2 * (1 - lam.toReal) * dI S z.re ^ 2 +
      (-‖w‖ ^ 2 + 2 * (1 - lam.toReal) * dI S w.re ^ 2)) / 2 = (-‖z‖ ^ 2 + -‖w‖ ^ 2) / 2 +
      (1 - lam.toReal) * (dI S z.re ^ 2 + dI S w.re ^ 2) := by ring
  rw [this, Real.exp_add]
  push_cast; ring

/-- `K_1`. -/
theorem Kker_one (S : Set ℝ) (z w : ℂ) :
    Kker S 1 z w = ginibre z w * ∫ t in freq S, gam (z + conj w - t) := by
  rw [Kker_of_ne_top S ENNReal.one_ne_top]
  have (t : ℝ) : ((J S 1 t / J S 1 t : ℝ) : ℂ) = 1 := by
    rw [div_self (J_one_pos S t).ne', ofReal_one]
  simp [this]

open Classical in
/-- `K_∞`. -/
theorem Kker_top (S : Set ℝ) (z w : ℂ) : Kker S ⊤ z w =
    if z.re ∈ S ∧ w.re ∈ S then
      ginibre z w * ∫ t in freq S, gam (z + conj w - t) * ((J S 1 t / J S ⊤ t : ℝ) : ℂ)
    else 0 := by
  rw [Kker, mLim_top, mLim_top]
  split_ifs with h
  · rw [indicator_of_mem (show z ∈ strip S from h.1), indicator_of_mem (show w ∈ strip S from h.2),
      sqrt_exp_mul_exp, Lker_eq, ← exp_mul_eq_ginibre, mul_assoc]
  · rcases not_and_or.1 h with h | h
    · rw [indicator_of_notMem (show z ∉ strip S from h)]; simp
    · rw [indicator_of_notMem (show w ∉ strip S from h)]; simp

theorem ginibre_self (z : ℂ) : ginibre z z = 1 := by
  rw [ginibre, mul_conj, Complex.normSq_eq_norm_sq, ← exp_zero]
  congr 1
  push_cast; ring

theorem isStripInterval_univ : IsStripInterval (univ : Set ℝ) :=
  ⟨isClosed_univ, ordConnected_univ, by simp⟩

theorem isStripInterval_Iic (a : ℝ) : IsStripInterval (Iic a) :=
  ⟨isClosed_Iic, ordConnected_Iic, by rw [interior_Iic]; exact nonempty_Iio⟩

theorem isStripInterval_Icc {a b : ℝ} (h : a < b) : IsStripInterval (Icc a b) :=
  ⟨isClosed_Icc, ordConnected_Icc, by rw [interior_Icc]; exact nonempty_Ioo.2 h⟩

theorem freq_univ : freq (univ : Set ℝ) = univ := by
  ext t; simp [mem_freq]

theorem freq_Iic (a : ℝ) : freq (Iic a) = Iio (2 * a) := by
  ext t
  rw [mem_freq, interior_Iic, mem_Iio, mem_Iio]
  constructor <;> intro h <;> linarith

theorem freq_Icc (a b : ℝ) : freq (Icc a b) = Ioo (2 * a) (2 * b) := by
  ext t
  rw [mem_freq, interior_Icc, mem_Ioo, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem J_univ (lam : ℝ≥0∞) (t : ℝ) : J univ lam t = J univ 1 t := by
  rw [J_one]
  by_cases h : lam = ⊤
  · rw [h, J_top_eq MeasurableSet.univ, J_one, image_univ,
      show range (fun u : ℝ ↦ 2 * u) = univ from
        (mul_left_surjective₀ (two_ne_zero (α := ℝ))).range_eq, Measure.restrict_univ,
      integral_sub_left_eq_self rgam volume t, integral_rgam, mul_one]
  · rw [← J_one univ, J_of_ne_top _ h, J_of_ne_top _ ENNReal.one_ne_top]
    simp [dI_of_mem (mem_univ _)]

/-- `I = ℝ` (532). -/
theorem Kker_univ (lam : ℝ≥0∞) : Kker univ lam = ginibre := by
  funext z w
  have h (t : ℝ) : J univ 1 t / J univ lam t = 1 := by
    rw [J_univ lam, div_self (J_one_pos _ t).ne']
  have hg := integral_gam_sub (z + conj w)
  by_cases hl : lam = ⊤
  · subst hl
    rw [Kker_top, ite_eq_left (by simp), freq_univ]
    simp [h, hg]
  · rw [Kker_of_ne_top _ hl, freq_univ]
    simp [h, hg, dI_of_mem (mem_univ _)]

/-- The half-plane. -/
theorem Kker_halfPlane (z w : ℂ) :
    Kker (Iic 0) 1 z w = ginibre z w * ∫ t : ℝ in Iic 0, gam (z + conj w - t) := by
  rw [Kker_one, freq_Iic, mul_zero, integral_Iic_eq_integral_Iio]

end AKMW.Fourier

end
