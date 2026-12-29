module

public import AKMW.Lib.Examples.CuspShape
public import AKMW.Defs.IsJordanDomain
public import TauCeti.Topology.JordanCurve.Interval
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The outside of the deltoid near its cusp

`ball (3/2) r \ deltoid` is a Jordan domain, parametrized by a rectangle in polar coordinates.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

theorem continuous_cuspg : Continuous cuspg := by unfold cuspg; fun_prop

theorem continuous_cuspf : Continuous cuspf := by
  unfold cuspf
  exact (continuous_cuspg.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
    (continuous_const.sub continuous_cuspg).sqrt

theorem cuspf_le_self {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2) : cuspf y ≤ y := by
  refine (pow_le_pow_iff_left₀ (cuspf_nonneg hy0) hy0 two_ne_zero).1 ?_
  rw [cuspf_sq hy0]
  have h := cuspg_eq hy
  have h1 := cuspg_nonneg hy0
  have h2 := cuspg_le_one hy
  set g := cuspg y
  rw [h]
  have h3 : g * (2 - g) ≤ (3 - g) ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg g)
  nlinarith [h4]

/-- The distance from the tip to the boundary points at depth `y`. -/
@[expose] noncomputable def cuspρ (y : ℝ) : ℝ := √(y ^ 2 + cuspf y ^ 2)

/-- The slope `f(y)/y`, continuous at `0`. -/
@[expose] noncomputable def cusph (y : ℝ) : ℝ := dslope cuspf 0 y

/-- The half opening angle of the outside of the deltoid at distance `ρ(y)`. -/
@[expose] noncomputable def cuspθ (y : ℝ) : ℝ := π - Real.arctan (cusph y)

/-- Polar coordinates for the outside of the deltoid. -/
@[expose] noncomputable def cuspK (p : ℝ × ℝ) : ℂ :=
  3 / 2 + cuspρ p.1 * Complex.exp (((p.2 * cuspθ p.1 : ℝ) : ℂ) * I)

theorem continuous_cusph : Continuous cusph := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact continuousAt_dslope_same.2 hasDerivAt_cuspf_zero.differentiableAt
  · exact (continuousAt_dslope_of_ne hy).2 continuous_cuspf.continuousAt

theorem continuous_cuspρ : Continuous cuspρ := by
  unfold cuspρ
  exact ((continuous_pow 2).add (continuous_cuspf.pow 2)).sqrt

theorem continuous_cuspθ : Continuous cuspθ :=
  continuous_const.sub (Real.continuous_arctan.comp continuous_cusph)

theorem continuous_cuspK : Continuous cuspK := by
  unfold cuspK
  refine continuous_const.add ((continuous_ofReal.comp (continuous_cuspρ.comp continuous_fst)).mul
    (Complex.continuous_exp.comp ((continuous_ofReal.comp (continuous_snd.mul
      (continuous_cuspθ.comp continuous_fst))).mul continuous_const)))

theorem cusph_eq {y : ℝ} (hy : 0 < y) : cusph y = cuspf y / y := by
  rw [cusph, dslope_of_ne _ hy.ne', slope_def_field, cuspf_zero, sub_zero, sub_zero]

theorem cusph_pos {y : ℝ} (hy : 0 < y) : 0 < cusph y := by
  rw [cusph_eq hy]; exact div_pos (cuspf_pos hy) hy

theorem cusph_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ cusph y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [cusph, dslope_same, hasDerivAt_cuspf_zero.deriv]
  · exact (cusph_pos hy).le

theorem cuspθ_pos (y : ℝ) : 0 < cuspθ y := by
  have := Real.arctan_lt_pi_div_two (cusph y)
  have := Real.pi_pos
  unfold cuspθ
  linarith

theorem cuspθ_le {y : ℝ} (hy : 0 ≤ y) : cuspθ y ≤ π := by
  have := Real.arctan_nonneg.2 (cusph_nonneg hy)
  unfold cuspθ
  linarith

theorem cuspθ_lt {y : ℝ} (hy : 0 < y) : cuspθ y < π := by
  have := Real.arctan_pos.2 (cusph_pos hy)
  unfold cuspθ
  linarith

theorem cuspρ_zero : cuspρ 0 = 0 := by simp [cuspρ, cuspf_zero]

theorem cuspρ_nonneg (y : ℝ) : 0 ≤ cuspρ y := Real.sqrt_nonneg _

theorem cuspρ_sq (y : ℝ) : cuspρ y ^ 2 = y ^ 2 + cuspf y ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem cuspρ_strictMonoOn : StrictMonoOn cuspρ (Icc 0 2) := by
  intro a ha b hb hab
  refine Real.sqrt_lt_sqrt (by positivity) (add_lt_add_of_lt_of_le
    (pow_lt_pow_left₀ hab ha.1 two_ne_zero) (cuspf_sq_mono ha.1 hab.le hb.2))

theorem cuspρ_pos {y : ℝ} (hy : 0 < y) : 0 < cuspρ y :=
  Real.sqrt_pos.2 (by positivity)

theorem cuspρ_cos_sin {y : ℝ} (hy : 0 ≤ y) :
    cuspρ y * Real.cos (cuspθ y) = -y ∧ cuspρ y * Real.sin (cuspθ y) = cuspf y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [cuspρ_zero, cuspf_zero]
  have h1 : cuspρ y = y * √(1 + cusph y ^ 2) := by
    rw [cusph_eq hy, cuspρ, ← Real.sqrt_sq hy.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hy.le]
    congr 1
    field_simp
  have h2 : √(1 + cusph y ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [cuspθ, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arctan, Real.sin_arctan, h1]
  refine ⟨by field_simp, ?_⟩
  rw [cusph_eq hy] at h2 ⊢
  field_simp

theorem cuspK_eq (y s : ℝ) : cuspK (y, s) =
    ((3 / 2 + cuspρ y * Real.cos (s * cuspθ y) : ℝ) : ℂ) +
      ((cuspρ y * Real.sin (s * cuspθ y) : ℝ) : ℂ) * I := by
  rw [cuspK, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  push_cast
  ring

theorem cuspK_one {y : ℝ} (hy : 0 ≤ y) :
    cuspK (y, 1) = ((3 / 2 - y : ℝ) : ℂ) + cuspf y * I := by
  rw [cuspK_eq, one_mul, (cuspρ_cos_sin hy).1, (cuspρ_cos_sin hy).2, ← sub_eq_add_neg]

theorem cuspK_neg_one {y : ℝ} (hy : 0 ≤ y) :
    cuspK (y, -1) = ((3 / 2 - y : ℝ) : ℂ) + (-cuspf y : ℝ) * I := by
  rw [cuspK_eq, neg_one_mul, Real.cos_neg, Real.sin_neg, mul_neg, (cuspρ_cos_sin hy).1,
    (cuspρ_cos_sin hy).2, ← sub_eq_add_neg]

theorem cuspK_zero (s : ℝ) : cuspK (0, s) = 3 / 2 := by simp [cuspK, cuspρ_zero]

theorem norm_cuspK_sub (y s : ℝ) : ‖cuspK (y, s) - 3 / 2‖ = cuspρ y := by
  rw [cuspK, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (cuspρ_nonneg y)]

/-- The radius of the disc around the tip. -/
@[expose] noncomputable def cuspR : ℝ := cuspρ (1 / 8)

theorem cuspR_pos : 0 < cuspR := cuspρ_pos (by norm_num)

theorem cuspR_lt : cuspR < 1 / 4 := by
  have h0 := cuspf_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  have h1 := cuspf_le_self (show (0 : ℝ) ≤ 1 / 8 by norm_num) (by norm_num)
  have h2 := pow_le_pow_left₀ h0 h1 2
  rw [cuspR, cuspρ, Real.sqrt_lt' (by norm_num)]
  nlinarith

/-- The outside of the deltoid near the tip. -/
@[expose] noncomputable def cuspU : Set ℂ := ball (3 / 2) cuspR \ deltoid

theorem cuspρ_lt_R {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1 / 8) : cuspρ y < cuspR :=
  cuspρ_strictMonoOn ⟨hy0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hy

/-- On the circle of radius `ρ(y)` the deltoid consists of the points of depth at least `y`. -/
theorem mem_deltoid_circle {z : ℂ} {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 8)
    (hz : ‖z - 3 / 2‖ = cuspρ y) : z ∈ deltoid ↔ y ≤ 3 / 2 - z.re := by
  set y' : ℝ := 3 / 2 - z.re with hy'
  set x : ℝ := z.im with hx
  have hz' : z = ((3 / 2 - y' : ℝ) : ℂ) + x * I := by rw [hy', sub_sub_cancel, hx, re_add_im]
  have hr : cuspρ y ≤ cuspR := by
    rcases hy.lt_or_eq with h | h
    · exact (cuspρ_lt_R hy0.le h).le
    · rw [h]; exact le_rfl
  have hyb : |y'| < 1 / 4 := by
    have h := abs_re_le_norm (z - 3 / 2)
    rw [sub_re, show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num, abs_sub_comm, hz] at h
    exact (h.trans hr).trans_lt cuspR_lt
  have hy1 := abs_lt.1 hyb
  have hsq : y' ^ 2 + x ^ 2 = y ^ 2 + cuspf y ^ 2 := by
    rw [← cuspρ_sq, ← hz, Complex.sq_norm, normSq_apply, sub_re, sub_im,
      show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num, show ((3 / 2 : ℂ)).im = 0 by norm_num, hy', hx]
    ring
  have hym : y ∈ Icc (0 : ℝ) 2 := ⟨hy0.le, by linarith⟩
  rcases lt_or_ge y' 0 with h0 | h0
  · refine iff_of_false ?_ (by linarith)
    rw [hz']
    exact notMem_deltoid_strip h0 (by linarith)
  have hy'm : y' ∈ Icc (0 : ℝ) 2 := ⟨h0, by linarith⟩
  have h1 : z ∈ deltoid ↔ |x| ≤ cuspf y' := by
    conv_lhs => rw [hz']
    exact mem_deltoid_iff_strip h0 (by linarith)
  have h2 : |x| ≤ cuspf y' ↔ x ^ 2 ≤ cuspf y' ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (cuspf_nonneg h0)]
  have h3 : x ^ 2 ≤ cuspf y' ^ 2 ↔ cuspρ y ^ 2 ≤ cuspρ y' ^ 2 := by
    rw [cuspρ_sq, cuspρ_sq, ← hsq]
    exact (add_le_add_iff_left _).symm
  rw [h1, h2, h3, pow_le_pow_iff_left₀ (cuspρ_nonneg _) (cuspρ_nonneg _) two_ne_zero,
    cuspρ_strictMonoOn.le_iff_le hym hy'm]

theorem cuspU_eq : cuspU = cuspK '' (Ioo (0 : ℝ) (1 / 8) ×ˢ Ioo (-1 : ℝ) 1) := by
  apply subset_antisymm
  · rintro z ⟨hzb, hzD⟩
    set ρ' : ℝ := ‖z - 3 / 2‖ with hρ'
    have h1 : 0 < ρ' := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hzD ?_)
      rw [h]; exact tip_mem
    have h2 : ρ' < cuspR := by rwa [mem_ball, dist_eq_norm] at hzb
    obtain ⟨y, hy, hρy⟩ : ρ' ∈ cuspρ '' Ioo 0 (1 / 8) := by
      refine intermediate_value_Ioo (by norm_num) continuous_cuspρ.continuousOn ?_
      rw [cuspρ_zero]
      exact ⟨h1, h2⟩
    set θ : ℝ := arg (z - 3 / 2) with hθ
    have hpol : z - 3 / 2 = ρ' * Complex.exp ((θ : ℂ) * I) :=
      (norm_mul_exp_arg_mul_I _).symm
    have hlt : 3 / 2 - z.re < y := by
      refine lt_of_not_ge fun h ↦ hzD ?_
      exact (mem_deltoid_circle hy.1 hy.2.le (by rw [hρy])).2 h
    have hre : z.re - 3 / 2 = ρ' * Real.cos θ := by
      have h := congrArg Complex.re hpol
      rwa [sub_re, re_ofReal_mul, exp_ofReal_mul_I_re,
        show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num] at h
    have hcos : Real.cos (cuspθ y) < Real.cos |θ| := by
      rw [Real.cos_abs]
      have h := (cuspρ_cos_sin hy.1.le).1
      rw [hρy] at h
      refine lt_of_mul_lt_mul_left ?_ h1.le
      rw [h]
      linarith
    have hθlt : |θ| < cuspθ y :=
      (Real.strictAntiOn_cos.lt_iff_gt ⟨(cuspθ_pos y).le, cuspθ_le hy.1.le⟩
        ⟨abs_nonneg _, abs_arg_le_pi _⟩).1 hcos
    have hθ0 := cuspθ_pos y
    refine ⟨(y, θ / cuspθ y), ⟨hy, ?_⟩, ?_⟩
    · have h := abs_lt.1 hθlt
      constructor
      · rw [lt_div_iff₀ hθ0]; linarith [h.1]
      · rw [div_lt_one hθ0]; exact h.2
    · rw [cuspK]
      simp only
      rw [div_mul_cancel₀ _ hθ0.ne', hρy, ← hpol, add_sub_cancel]
  · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    have hn := norm_cuspK_sub y s
    refine ⟨?_, fun hD ↦ ?_⟩
    · rw [mem_ball, dist_eq_norm, hn]
      exact cuspρ_lt_R hy.1.le hy.2
    have h := (mem_deltoid_circle hy.1 hy.2.le hn).1 hD
    have hs1 : |s| < 1 := abs_lt.2 hs
    have hθ0 := cuspθ_pos y
    have hlt : |s * cuspθ y| < cuspθ y := by
      rw [abs_mul, abs_of_pos hθ0]
      exact mul_lt_of_lt_one_left hθ0 hs1
    have hcos : Real.cos (cuspθ y) < Real.cos (s * cuspθ y) := by
      rw [← Real.cos_abs (s * cuspθ y)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, hlt.le.trans (cuspθ_le hy.1.le)⟩
        ⟨hθ0.le, cuspθ_le hy.1.le⟩ hlt
    have h2 := mul_lt_mul_of_pos_left hcos (cuspρ_pos hy.1)
    rw [(cuspρ_cos_sin hy.1.le).1] at h2
    have h3 : (cuspK (y, s)).re = 3 / 2 + cuspρ y * Real.cos (s * cuspθ y) := by
      rw [cuspK_eq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rw [h3] at h
    linarith

/-- The boundary loop of the outside domain. -/
@[expose] noncomputable def cuspLoop (t : ℝ) : ℂ :=
  if t ≤ 1 then cuspK (t / 8, 1) else
    if t ≤ 2 then cuspK (1 / 8, 3 - 2 * t) else cuspK ((3 - t) / 8, -1)

theorem continuous_cuspLoop : Continuous cuspLoop := by
  have hK := continuous_cuspK
  have h1 : Continuous fun t : ℝ ↦ cuspK (t / 8, 1) :=
    hK.comp ((continuous_id.div_const 8).prodMk continuous_const)
  have h2 : Continuous fun t : ℝ ↦ cuspK (1 / 8, 3 - 2 * t) :=
    hK.comp (continuous_const.prodMk (by fun_prop))
  have h3 : Continuous fun t : ℝ ↦ cuspK ((3 - t) / 8, -1) :=
    hK.comp (Continuous.prodMk (by fun_prop) continuous_const)
  refine h1.if_le (h2.if_le h3 continuous_id continuous_const fun t ht ↦ ?_) continuous_id
    continuous_const fun t ht ↦ ?_
  · rw [ht]; norm_num
  · rw [ht, ite_eq_left (by norm_num : (1 : ℝ) ≤ 2)]; norm_num

theorem injOn_cuspLoop : InjOn cuspLoop (Ico 0 3) := by
  have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 8 ∈ Icc (0 : ℝ) 2 := fun t h0 h1 ↦
    ⟨by linarith, by linarith⟩
  have h18 : (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have s1 : ∀ t : ℝ, t ≤ 1 → cuspLoop t = cuspK (t / 8, 1) := fun t h ↦ ite_eq_left h
  have s2 : ∀ t : ℝ, 1 < t → t ≤ 2 → cuspLoop t = cuspK (1 / 8, 3 - 2 * t) := fun t h h' ↦ by
    rw [cuspLoop, ite_eq_right h.not_ge, ite_eq_left h']
  have s3 : ∀ t : ℝ, 2 < t → cuspLoop t = cuspK ((3 - t) / 8, -1) := fun t h ↦ by
    rw [cuspLoop, ite_eq_right (by linarith), ite_eq_right h.not_ge]
  -- the middle arc
  have m2 : ∀ a b : ℝ, 1 ≤ a → a ≤ 2 → 1 ≤ b → b ≤ 2 →
      cuspK (1 / 8, 3 - 2 * a) = cuspK (1 / 8, 3 - 2 * b) → a = b := by
    intro a b ha ha' hb hb' h
    have hθ0 := cuspθ_pos (1 / 8)
    have hθ1 := cuspθ_lt (show (0 : ℝ) < 1 / 8 by norm_num)
    have hbound : ∀ c : ℝ, 1 ≤ c → c ≤ 2 → |(3 - 2 * c) * cuspθ (1 / 8)| < π := by
      intro c hc hc'
      rw [abs_mul, abs_of_pos hθ0]
      exact (mul_le_of_le_one_left hθ0.le (abs_le.2 ⟨by linarith, by linarith⟩)).trans_lt hθ1
    have h' := mul_left_cancel₀ (ofReal_ne_zero.2 (cuspρ_pos (show (0 : ℝ) < 1 / 8 by norm_num)).ne')
      (add_left_cancel h)
    have ha2 := abs_lt.1 (hbound a ha ha')
    have hb2 := abs_lt.1 (hbound b hb hb')
    have h'' := exp_inj_of_neg_pi_lt_of_le_pi (by simpa using ha2.1) (by simpa using ha2.2.le)
      (by simpa using hb2.1) (by simpa using hb2.2.le) h'
    have h3 := congrArg Complex.im h''
    simp only [mul_I_im, ofReal_re] at h3
    have := mul_right_cancel₀ hθ0.ne' h3
    linarith
  have key : ∀ a b : ℝ, 0 ≤ a → a < 3 → 0 ≤ b → b < 3 → a ≤ b → cuspLoop a = cuspLoop b →
      a = b := by
    intro a b ha ha' hb hb' hab h
    have hn := congrArg (fun z : ℂ ↦ ‖z - 3 / 2‖) h
    have hρ : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 2 → v ∈ Icc (0 : ℝ) 2 → cuspρ u = cuspρ v → u = v :=
      fun u v hu hv ↦ (cuspρ_strictMonoOn.injOn.eq_iff hu hv).1
    rcases le_or_gt b 1 with hb1 | hb1
    · have ha1 := hab.trans hb1
      rw [s1 a ha1, s1 b hb1] at hn
      simp only [norm_cuspK_sub] at hn
      have := hρ _ _ (hmem a ha ha1) (hmem b hb hb1) hn
      linarith
    rcases le_or_gt b 2 with hb2 | hb2
    · rcases le_or_gt a 1 with ha1 | ha1
      · rw [s1 a ha1, s2 b hb1 hb2] at hn h
        simp only [norm_cuspK_sub] at hn
        have h8 := hρ _ _ (hmem a ha ha1) h18 hn
        have ha8 : a = 1 := by linarith
        rw [ha8, show cuspK (1 / 8, (1 : ℝ)) = cuspK (1 / 8, 3 - 2 * 1) by norm_num] at h
        rw [ha8]
        exact m2 1 b le_rfl one_le_two hb1.le hb2 h
      · rw [s2 a ha1 (hab.trans hb2), s2 b hb1 hb2] at h
        exact m2 a b ha1.le (hab.trans hb2) hb1.le hb2 h
    have hb3 : (3 - b) / 8 ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
    rcases le_or_gt a 1 with ha1 | ha1
    · rw [s1 a ha1, s3 b hb2, cuspK_one (by positivity), cuspK_neg_one hb3.1] at h
      have h1 := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at h1
      have h2 := cuspf_pos (show 0 < (3 - b) / 8 by linarith)
      have h3 := cuspf_nonneg (show 0 ≤ a / 8 by positivity)
      linarith
    rcases le_or_gt a 2 with ha2 | ha2
    · rw [s2 a ha1 ha2, s3 b hb2] at hn
      simp only [norm_cuspK_sub] at hn
      have := hρ _ _ h18 hb3 hn
      linarith
    have ha3 : (3 - a) / 8 ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
    rw [s3 a ha2, s3 b hb2] at hn
    simp only [norm_cuspK_sub] at hn
    have := hρ _ _ ha3 hb3 hn
    linarith
  intro a ha b hb h
  rcases le_total a b with hab | hab
  · exact key a b ha.1 ha.2 hb.1 hb.2 hab h
  · exact (key b a hb.1 hb.2 ha.1 ha.2 hab h.symm).symm

theorem isOpen_cuspU : IsOpen cuspU := isOpen_ball.sdiff isCompact_deltoid.isClosed

theorem closure_cuspU : closure cuspU = cuspK '' (Icc (0 : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1) := by
  have h : closure (Ioo (0 : ℝ) (1 / 8) ×ˢ Ioo (-1 : ℝ) 1) =
      Icc (0 : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
  rw [cuspU_eq, ← h]
  refine (image_closure_of_isCompact ?_ continuous_cuspK.continuousOn).symm
  rw [h]
  exact isCompact_Icc.prod isCompact_Icc

theorem frontier_cuspU : frontier cuspU = cuspLoop '' Icc 0 3 := by
  have hD : ∀ y s : ℝ, 0 ≤ y → y ≤ 1 / 8 → (s = 1 ∨ s = -1) → cuspK (y, s) ∈ deltoid := by
    intro y s h0 h1 hs
    rcases hs with rfl | rfl
    · rw [cuspK_one h0]
      exact (mem_deltoid_iff_strip h0 (by linarith)).2 (abs_of_nonneg (cuspf_nonneg h0)).le
    · rw [cuspK_neg_one h0]
      refine (mem_deltoid_iff_strip h0 (by linarith)).2 ?_
      rw [abs_neg, abs_of_nonneg (cuspf_nonneg h0)]
  rw [isOpen_cuspU.frontier_eq, closure_cuspU]
  apply subset_antisymm
  · rintro z ⟨⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩, hU⟩
    change y ∈ Icc (0 : ℝ) (1 / 8) at hy
    change s ∈ Icc (-1 : ℝ) 1 at hs
    rcases hy.1.eq_or_lt with h0 | h0
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      rw [cuspLoop, ite_eq_left zero_le_one, zero_div, cuspK_zero, ← h0, cuspK_zero]
    rcases hy.2.eq_or_lt with h8 | h8
    · refine ⟨(3 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rcases le_or_gt ((3 - s) / 2) 1 with h | h
      · have hs1 : s = 1 := by linarith [hs.2]
        rw [cuspLoop, ite_eq_left h, h8, hs1]
        norm_num
      · rw [cuspLoop, ite_eq_right h.not_ge, ite_eq_left (by linarith [hs.1]), h8,
          show 3 - 2 * ((3 - s) / 2) = s by ring]
    rcases hs.2.eq_or_lt with h1 | h1
    · refine ⟨8 * y, ⟨by linarith, by linarith⟩, ?_⟩
      rw [cuspLoop, ite_eq_left (by linarith), h1, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
    rcases hs.1.eq_or_lt with h2 | h2
    · refine ⟨3 - 8 * y, ⟨by linarith, by linarith⟩, ?_⟩
      rw [cuspLoop, ite_eq_right (by linarith), ite_eq_right (by linarith), ← h2,
        show (3 - (3 - 8 * y)) / 8 = y by ring]
    exact absurd (cuspU_eq ▸ mem_image_of_mem cuspK (mk_mem_prod ⟨h0, h8⟩ ⟨h2, h1⟩)) hU
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t 1 with h1 | h1
    · rw [cuspLoop, ite_eq_left h1]
      have h0 : 0 ≤ t / 8 := by linarith [ht.1]
      have h8 : t / 8 ≤ 1 / 8 := by linarith
      exact ⟨mem_image_of_mem _ (mk_mem_prod ⟨h0, h8⟩ ⟨by norm_num, le_rfl⟩),
        fun h ↦ h.2 (hD _ _ h0 h8 (Or.inl rfl))⟩
    rcases le_or_gt t 2 with h2 | h2
    · rw [cuspLoop, ite_eq_right h1.not_ge, ite_eq_left h2]
      refine ⟨mem_image_of_mem _ (mk_mem_prod ⟨by norm_num, le_rfl⟩
        ⟨by linarith, by linarith⟩), fun h ↦ ?_⟩
      have h3 := h.1
      rw [mem_ball, dist_eq_norm, norm_cuspK_sub] at h3
      exact lt_irrefl _ h3
    · rw [cuspLoop, ite_eq_right h1.not_ge, ite_eq_right h2.not_ge]
      have h0 : 0 ≤ (3 - t) / 8 := by linarith [ht.2]
      have h8 : (3 - t) / 8 ≤ 1 / 8 := by linarith
      exact ⟨mem_image_of_mem _ (mk_mem_prod ⟨h0, h8⟩ ⟨le_rfl, by norm_num⟩),
        fun h ↦ h.2 (hD _ _ h0 h8 (Or.inr rfl))⟩

theorem isJordanDomain_cuspU : IsJordanDomain cuspU where
  isOpen := isOpen_cuspU
  connected := by
    rw [cuspU_eq]
    exact ((isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num))).image _
      continuous_cuspK.continuousOn
  bounded := isBounded_ball.subset sdiff_subset
  jordan := by
    rw [frontier_cuspU]
    refine TauCeti.isJordanCurve_image_Icc (by norm_num) continuous_cuspLoop.continuousOn ?_
      injOn_cuspLoop
    rw [cuspLoop, ite_eq_left zero_le_one, zero_div, cuspK_zero, cuspLoop,
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), sub_self, zero_div, cuspK_zero]

theorem tip_mem_frontier : (3 / 2 : ℂ) ∈ frontier deltoid := by
  refine ⟨subset_closure tip_mem, fun h ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  set t : ℝ := min (r / 2) (1 / 8) with ht
  have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht1 : t ≤ 1 / 8 := min_le_right _ _
  have h1 : ((3 / 2 - -t : ℝ) : ℂ) + (0 : ℝ) * I ∈ ball (3 / 2 : ℂ) r := by
    have h2 : ((3 / 2 - -t : ℝ) : ℂ) + (0 : ℝ) * I - 3 / 2 = (t : ℂ) := by push_cast; ring
    rw [mem_ball, dist_eq_norm, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  exact notMem_deltoid_strip (by linarith) (by linarith) (interior_subset (hsub h1))

end AKMW.Examples

end
