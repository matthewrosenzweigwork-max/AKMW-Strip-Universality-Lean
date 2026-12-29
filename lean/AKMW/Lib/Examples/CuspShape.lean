module

public import AKMW.Lib.Examples.DeltoidMaps
public import AKMW.Defs.HasOneBranch
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cusp of the deltoid at `3/2`

The two arcs `x = ±f(y)` with `z = 3/2 - y + ix`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

/-- `1 - cos θ` at the boundary point of depth `y`. -/
@[expose] noncomputable def cuspg (y : ℝ) : ℝ := (3 - √(9 - 4 * y)) / 2

/-- The half width of the deltoid at depth `y` below the tip. -/
@[expose] noncomputable def cuspf (y : ℝ) : ℝ := cuspg y ^ (3 / 2 : ℝ) * √(2 - cuspg y)

theorem cuspg_zero : cuspg 0 = 0 := by
  have h : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [cuspg, mul_zero, sub_zero, h, sub_self, zero_div]

theorem cuspg_monotone : Monotone cuspg := by
  intro a b hab
  have h : √(9 - 4 * b) ≤ √(9 - 4 * a) := Real.sqrt_le_sqrt (by linarith)
  unfold cuspg
  linarith

theorem cuspg_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ cuspg y :=
  cuspg_zero ▸ cuspg_monotone hy

theorem cuspg_pos {y : ℝ} (hy : 0 < y) : 0 < cuspg y := by
  have h : √(9 - 4 * y) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  unfold cuspg
  linarith

theorem cuspg_le_one {y : ℝ} (hy : y ≤ 2) : cuspg y ≤ 1 := by
  have h : 1 ≤ √(9 - 4 * y) := Real.one_le_sqrt.2 (by linarith)
  unfold cuspg
  linarith

theorem two_sub_cuspg_pos (y : ℝ) : 0 < 2 - cuspg y := by
  have h := Real.sqrt_nonneg (9 - 4 * y)
  unfold cuspg
  linarith

theorem cuspg_eq {y : ℝ} (hy : y ≤ 2) : y = cuspg y * (3 - cuspg y) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 9 - 4 * y by linarith)
  unfold cuspg
  linear_combination (1 / 4 : ℝ) * h

theorem cuspf_sq {y : ℝ} (hy : 0 ≤ y) : cuspf y ^ 2 = cuspg y ^ 3 * (2 - cuspg y) := by
  have hg := cuspg_nonneg hy
  rw [cuspf, mul_pow, Real.sq_sqrt (two_sub_cuspg_pos y).le]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hg, ← Real.rpow_natCast (cuspg y) 3]
  norm_num

theorem cuspf_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ cuspf y :=
  mul_nonneg (Real.rpow_nonneg (cuspg_nonneg hy) _) (Real.sqrt_nonneg _)

theorem cuspf_pos {y : ℝ} (hy : 0 < y) : 0 < cuspf y :=
  mul_pos (Real.rpow_pos_of_pos (cuspg_pos hy) _) (Real.sqrt_pos.2 (two_sub_cuspg_pos y))

theorem cuspf_zero : cuspf 0 = 0 := by
  rw [cuspf, cuspg_zero, Real.zero_rpow (by norm_num), zero_mul]

theorem cuspf_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    cuspf a ^ 2 ≤ cuspf b ^ 2 := by
  rw [cuspf_sq ha, cuspf_sq (ha.trans hab)]
  have h1 := cuspg_nonneg ha
  have h2 := cuspg_monotone hab
  have h3 := cuspg_le_one hb
  set u := cuspg a
  set v := cuspg b
  have h4 : 0 ≤ (v - u) * (2 * (u ^ 2 + u * v + v ^ 2) - (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)) := by
    have hu1 : u ≤ 1 := h2.trans h3
    have hu : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one h1 hu1 (by norm_num)
    have hv : v ^ 3 ≤ v ^ 2 := pow_le_pow_of_le_one (h1.trans h2) h3 (by norm_num)
    have huv : u ^ 2 * v + u * v ^ 2 ≤ u ^ 2 + 2 * (u * v) := by
      have h5 : u ^ 2 * v ≤ u ^ 2 := mul_le_of_le_one_right (sq_nonneg _) h3
      have h6 : u * v ^ 2 ≤ u * v := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg h1 (h1.trans h2)) h3
      nlinarith [mul_nonneg h1 (h1.trans h2)]
    refine mul_nonneg (sub_nonneg.2 h2) ?_
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg h1 (h1.trans h2)]
  nlinarith [h4]

theorem contDiffAt_cuspg {y : ℝ} (hy : y < 9 / 4) : ContDiffAt ℝ 1 cuspg y := by
  have h : ContDiffAt ℝ 1 (fun y : ℝ ↦ √(9 - 4 * y)) y :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt (by
      have : (0 : ℝ) < 9 - 4 * y := by linarith
      exact this.ne')
  exact (contDiffAt_const.sub h).div_const 2

theorem contDiffAt_cuspf {y : ℝ} (hy : y < 9 / 4) : ContDiffAt ℝ 1 cuspf y := by
  have h1 : ContDiffAt ℝ 1 (fun y ↦ cuspg y ^ (3 / 2 : ℝ)) y :=
    (Real.contDiff_rpow_const_of_le (p := 3 / 2) (n := 1) (by norm_num)).contDiffAt.comp y
      (contDiffAt_cuspg hy)
  have h2 : ContDiffAt ℝ 1 (fun y ↦ √(2 - cuspg y)) y :=
    (contDiffAt_const.sub (contDiffAt_cuspg hy)).sqrt (two_sub_cuspg_pos y).ne'
  exact h1.mul h2

theorem hasDerivAt_cuspg_zero : HasDerivAt cuspg (1 / 3) 0 := by
  have h9 : √(9 - 4 * (0 : ℝ)) = 3 := by
    rw [mul_zero, sub_zero, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 4).const_sub 9).sqrt
    (by norm_num)).const_sub 3 |>.div_const 2
  refine h.congr_deriv ?_
  simp only [id]
  rw [h9]
  norm_num

theorem hasDerivAt_cuspf_zero : HasDerivAt cuspf 0 0 := by
  have h1 : HasDerivAt (fun y ↦ cuspg y ^ (3 / 2 : ℝ)) 0 0 := by
    have h := hasDerivAt_cuspg_zero.rpow_const (p := 3 / 2) (Or.inr (by norm_num))
    refine h.congr_deriv ?_
    rw [cuspg_zero, Real.zero_rpow (by norm_num), mul_zero]
  have h2 : DifferentiableAt ℝ (fun y ↦ √(2 - cuspg y)) 0 :=
    (hasDerivAt_cuspg_zero.differentiableAt.const_sub 2).sqrt (two_sub_cuspg_pos 0).ne'
  refine (h1.mul h2.hasDerivAt).congr_deriv ?_
  rw [cuspg_zero, Real.zero_rpow (by norm_num), zero_mul, zero_mul, add_zero]

/-! ### Membership near the tip -/

theorem cuspF_strip (s x : ℝ) : cuspF (s + x * I) =
    16 * (x ^ 2) ^ 2 + (32 * s ^ 2 + 192 * s + 72) * x ^ 2 + (2 * s - 3) ^ 3 * (2 * s + 1) := by
  have h1 : ‖(s : ℂ) + x * I‖ ^ 2 = s ^ 2 + x ^ 2 := by
    rw [Complex.sq_norm, normSq_add_mul_I]
  have h2 : (((s : ℂ) + x * I) ^ 3).re = s ^ 3 - 3 * s * x ^ 2 := by
    have h : ((s : ℂ) + x * I) ^ 3 = ((s ^ 3 - 3 * s * x ^ 2 : ℝ) : ℂ) +
        ((3 * s ^ 2 * x - x ^ 3 : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (3 * (s : ℂ) * x ^ 2 + (x : ℂ) ^ 3 * I) * I_sq
    rw [h, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  rw [cuspF, show ‖(s : ℂ) + x * I‖ ^ 4 = (‖(s : ℂ) + x * I‖ ^ 2) ^ 2 by ring, h1, h2]
  ring

theorem cuspF_boundary {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2) {x : ℝ} (hx : x ^ 2 = cuspf y ^ 2) :
    cuspF (((3 / 2 - y : ℝ) : ℂ) + x * I) = 0 := by
  rw [cuspF_strip, hx, cuspf_sq hy0]
  have h := cuspg_eq hy
  set g := cuspg y
  rw [h]
  ring

theorem mem_deltoid_iff_strip {y x : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) :
    ((3 / 2 - y : ℝ) : ℂ) + x * I ∈ deltoid ↔ |x| ≤ cuspf y := by
  have h0 := cuspF_boundary hy0 (by linarith) (x := cuspf y) rfl
  rw [deltoid_eq]
  change cuspF _ ≤ 0 ↔ _
  rw [cuspF_strip] at h0 ⊢
  set s : ℝ := 3 / 2 - y with hs
  have hA : 0 < 32 * s ^ 2 + 192 * s + 72 := by
    have : 0 ≤ s := by rw [hs]; linarith
    positivity
  have hmono : StrictMonoOn (fun u : ℝ ↦ 16 * u ^ 2 + (32 * s ^ 2 + 192 * s + 72) * u +
      (2 * s - 3) ^ 3 * (2 * s + 1)) (Ici 0) := by
    intro a (ha : 0 ≤ a) b _ hab
    have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
    have h2 := mul_lt_mul_of_pos_left hab hA
    simp only
    linarith
  have h := hmono.le_iff_le (mem_Ici.2 (sq_nonneg x)) (mem_Ici.2 (sq_nonneg (cuspf y)))
  simp only [h0] at h
  rw [h, sq_le_sq, abs_of_nonneg (cuspf_nonneg hy0)]

theorem notMem_deltoid_strip {y x : ℝ} (hy0 : y < 0) (hy : -(1 / 4) ≤ y) :
    ((3 / 2 - y : ℝ) : ℂ) + x * I ∉ deltoid := by
  rw [deltoid_eq]
  change ¬cuspF _ ≤ 0
  rw [not_le, cuspF_strip]
  set s : ℝ := 3 / 2 - y with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have h1 : 0 < (2 * s - 3) ^ 3 * (2 * s + 1) := by
    have h2 : 0 < 2 * s - 3 := by rw [hs]; linarith
    have h3 : 0 < 2 * s + 1 := by linarith
    exact mul_pos (pow_pos h2 3) h3
  have h4 : 0 ≤ (32 * s ^ 2 + 192 * s + 72) * x ^ 2 := by positivity
  have h5 : 0 ≤ 16 * (x ^ 2) ^ 2 := by positivity
  linarith

/-- The point at depth `y` and abscissa `x`. -/
theorem tip_coord (x y : ℝ) :
    (3 / 2 : ℂ) + I * ((x : ℂ) + (y : ℂ) * I) = ((3 / 2 - y : ℝ) : ℂ) + x * I := by
  push_cast
  linear_combination (y : ℂ) * I_sq

theorem tip_mem : (3 / 2 : ℂ) ∈ deltoid := by
  have h := (mem_deltoid_iff_strip (x := 0) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4)).2
    (by rw [abs_zero, cuspf_zero])
  have h' : ((3 / 2 - 0 : ℝ) : ℂ) + (0 : ℝ) * I = 3 / 2 := by push_cast; ring
  rwa [h'] at h

theorem isArcPair_cusp : IsArcPair (fun y ↦ -cuspf y) cuspf (1 / 4) := by
  have hsm : ContDiffOn ℝ 1 cuspf (Ico 0 (1 / 4)) := fun y hy ↦
    (contDiffAt_cuspf (by linarith [hy.2])).contDiffWithinAt
  refine ⟨by norm_num, hsm.neg, hsm, by simp [cuspf_zero], cuspf_zero, ?_,
    hasDerivAt_cuspf_zero.hasDerivWithinAt, fun y hy ↦ ?_⟩
  · have h := hasDerivAt_cuspf_zero.neg.hasDerivWithinAt (s := Ico (0 : ℝ) (1 / 4))
    rwa [neg_zero] at h
  · have := cuspf_pos hy.1
    linarith

theorem hasOneBranch_deltoid :
    HasOneBranch deltoid (3 / 2) I (fun y ↦ -cuspf y) cuspf (1 / 4) := by
  refine ⟨norm_I, isArcPair_cusp, 1 / 8, by norm_num, ?_⟩
  ext Z
  refine and_congr_left fun hZ ↦ ?_
  set x : ℝ := Z.im with hx
  set y : ℝ := 3 / 2 - Z.re with hy
  have hZ' : Z = ((3 / 2 - y : ℝ) : ℂ) + x * I := by
    rw [hy, sub_sub_cancel, hx, re_add_im]
  have hnorm : ‖Z - 3 / 2‖ < 1 / 8 := by rwa [mem_ball, dist_eq_norm] at hZ
  have hyb : |y| < 1 / 8 := by
    refine lt_of_le_of_lt ?_ hnorm
    have h := abs_re_le_norm (Z - 3 / 2)
    rw [sub_re, show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num, abs_sub_comm] at h
    exact h
  have hy1 := abs_lt.1 hyb
  have hbr : Z ∈ branch (3 / 2) I (fun y ↦ -cuspf y) cuspf (1 / 4) ↔ 0 < y ∧ |x| ≤ cuspf y := by
    constructor
    · rintro ⟨x', y', h1, h2, h3, h4, h5⟩
      rw [tip_coord, hZ'] at h5
      have h6 := congrArg Complex.re h5
      have h7 := congrArg Complex.im h5
      simp only [add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im, neg_zero, add_zero,
        zero_add] at h6 h7
      have h8 : y = y' := by linarith
      rw [h8, h7]
      exact ⟨h1, abs_le.2 ⟨h3, h4⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x, y, h1, by linarith, (abs_le.1 h2).1, (abs_le.1 h2).2,
        by rw [tip_coord]; exact hZ'⟩
  rw [mem_union, mem_singleton_iff, hbr]
  constructor
  · intro h
    rcases lt_trichotomy y 0 with h0 | h0 | h0
    · exact absurd (hZ' ▸ h) (notMem_deltoid_strip h0 (by linarith))
    · have h1 := (mem_deltoid_iff_strip h0.ge (by linarith)).1 (hZ' ▸ h)
      rw [h0, cuspf_zero] at h1
      have h2 : x = 0 := abs_nonpos_iff.1 h1
      left
      rw [hZ', h0, h2]
      push_cast
      ring
    · exact Or.inr ⟨h0, (mem_deltoid_iff_strip h0.le (by linarith)).1 (hZ' ▸ h)⟩
  · rintro (h | ⟨h1, h2⟩)
    · rw [h]; exact tip_mem
    · rw [hZ']
      exact (mem_deltoid_iff_strip h1.le (by linarith)).2 h2

theorem tendsto_cusp_width :
    Tendsto (fun y ↦ (cuspf y - -cuspf y) / ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hq : Tendsto (fun y ↦ cuspg y / y) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := hasDerivAt_cuspg_zero.tendsto_slope_zero_right
    refine h.congr fun t ↦ ?_
    rw [zero_add, cuspg_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hg : Tendsto cuspg (𝓝[>] 0) (𝓝 0) := by
    have h := hasDerivAt_cuspg_zero.continuousAt.tendsto
    rw [cuspg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun y ↦ 2 * √(2 - cuspg y) * (cuspg y / y / (2 / 3)) ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 (2 * √(2 - 0) * (1 / 3 / (2 / 3)) ^ (3 / 2 : ℝ))) :=
    (((hg.const_sub 2).sqrt).const_mul 2).mul
      ((hq.div_const _).rpow_const (Or.inr (by norm_num)))
  have hval : 2 * √(2 - 0) * (1 / 3 / (2 / 3) : ℝ) ^ (3 / 2 : ℝ) = 1 := by
    have h1 : (1 / 3 / (2 / 3) : ℝ) = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 1 / 2 * √(1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h3 : √(2 : ℝ) * √(1 / 2) = 1 := by
      rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
    rw [sub_zero, h1, h2]
    linear_combination h3
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hg0 := cuspg_nonneg hy.le
  have h1 : 0 < y ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have h2 : 0 < (2 / 3 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.div_rpow (div_nonneg hg0 hy.le) (by norm_num), Real.div_rpow hg0 hy.le, cuspf]
  field_simp
  ring

end AKMW.Examples

end
