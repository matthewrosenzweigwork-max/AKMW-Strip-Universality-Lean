module

public import AKMW.Defs.Deltoid
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The deltoid: its two parametrizations and its equation

`G a = a + conj a² / 2` maps the closed unit disc bijectively onto the deltoid, and
`φ ξ = ξ + ξ⁻² / 2` maps the exterior of the unit disc bijectively onto its complement. The
deltoid is the set where `16|z|⁴ - 64 Re z³ + 72|z|² - 27 ≤ 0`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Examples

/-- The parametrization of the deltoid by the closed disc. -/
@[expose] noncomputable def cuspG (a : ℂ) : ℂ := a + conj a ^ 2 / 2

/-- The conformal map of the exterior of the unit disc onto the complement of the deltoid. -/
@[expose] noncomputable def cuspPhi (ξ : ℂ) : ℂ := ξ + ξ⁻¹ ^ 2 / 2

/-- The equation of the deltoid. -/
@[expose] noncomputable def cuspF (z : ℂ) : ℝ :=
  16 * ‖z‖ ^ 4 - 64 * (z ^ 3).re + 72 * ‖z‖ ^ 2 - 27

theorem continuous_cuspG : Continuous cuspG :=
  continuous_id.add ((continuous_conj.pow 2).div_const 2)

theorem continuous_cuspF : Continuous cuspF := by
  unfold cuspF; fun_prop

theorem continuousOn_cuspPhi : ContinuousOn cuspPhi {ξ | ξ ≠ 0} :=
  continuousOn_id.add (((continuousOn_id.inv₀ fun _ h ↦ h).pow 2).div_const 2)

theorem cuspF_eq (z : ℂ) : (cuspF z : ℂ) =
    16 * (z * conj z) ^ 2 - 32 * (z ^ 3 + conj z ^ 3) + 72 * (z * conj z) - 27 := by
  have h1 : (‖z‖ : ℂ) ^ 2 = z * conj z := (mul_conj' z).symm
  have h2 : (((z ^ 3).re : ℝ) : ℂ) = (z ^ 3 + conj z ^ 3) / 2 := by
    rw [re_eq_add_conj, map_pow]
  have h3 : (‖z‖ : ℂ) ^ 4 = (z * conj z) ^ 2 := by rw [← h1]; ring
  rw [cuspF]
  push_cast
  rw [h1, h2, h3]
  ring

theorem cuspF_cuspG (a : ℂ) :
    cuspF (cuspG a) = (‖a‖ ^ 2 - 1) ^ 2 * (8 * (a ^ 3).re + ‖a‖ ^ 4 + 18 * ‖a‖ ^ 2 - 27) := by
  apply ofReal_injective
  have h1 : (‖a‖ : ℂ) ^ 2 = a * conj a := (mul_conj' a).symm
  have h2 : (((a ^ 3).re : ℝ) : ℂ) = (a ^ 3 + conj a ^ 3) / 2 := by
    rw [re_eq_add_conj, map_pow]
  have h3 : (‖a‖ : ℂ) ^ 4 = (a * conj a) ^ 2 := by rw [← h1]; ring
  have h4 : conj (cuspG a) = conj a + a ^ 2 / 2 := by
    simp [cuspG, map_ofNat]
  rw [cuspF_eq, h4, cuspG]
  push_cast
  rw [h1, h2, h3]
  ring
theorem cuspF_cuspPhi {ξ : ℂ} (hξ : ξ ≠ 0) :
    cuspF (cuspPhi ξ) = (‖ξ‖ ^ 2 - 1) * ‖2 * ξ ^ 2 - ξ * conj ξ ^ 2 - conj ξ‖ ^ 2 *
      (16 * ‖ξ‖ ^ 8 - 8 * ‖ξ‖ ^ 6 - 4 * (ξ ^ 3).re - 3 * ‖ξ‖ ^ 4 - ‖ξ‖ ^ 2) / ‖ξ‖ ^ 12 := by
  apply ofReal_injective
  have hc : conj ξ ≠ 0 := by simpa using hξ
  have h1 : (‖ξ‖ : ℂ) ^ 2 = ξ * conj ξ := (mul_conj' ξ).symm
  have h2 : (((ξ ^ 3).re : ℝ) : ℂ) = (ξ ^ 3 + conj ξ ^ 3) / 2 := by
    rw [re_eq_add_conj, map_pow]
  have h4 : (‖ξ‖ : ℂ) ^ 4 = (ξ * conj ξ) ^ 2 := by rw [← h1]; ring
  have h6 : (‖ξ‖ : ℂ) ^ 6 = (ξ * conj ξ) ^ 3 := by rw [← h1]; ring
  have h8 : (‖ξ‖ : ℂ) ^ 8 = (ξ * conj ξ) ^ 4 := by rw [← h1]; ring
  have h12 : (‖ξ‖ : ℂ) ^ 12 = (ξ * conj ξ) ^ 6 := by rw [← h1]; ring
  have h5 : (‖2 * ξ ^ 2 - ξ * conj ξ ^ 2 - conj ξ‖ : ℂ) ^ 2 =
      (2 * ξ ^ 2 - ξ * conj ξ ^ 2 - conj ξ) * (2 * conj ξ ^ 2 - conj ξ * ξ ^ 2 - ξ) := by
    rw [← mul_conj']
    simp [map_ofNat]
  have h9 : conj (cuspPhi ξ) = conj ξ + (conj ξ)⁻¹ ^ 2 / 2 := by
    simp [cuspPhi, map_ofNat]
  rw [cuspF_eq, h9, cuspPhi]
  push_cast
  rw [h5, h1, h2, h4, h6, h8, h12]
  field_simp
  ring

/-! ### Behaviour of `F` along rays -/

/-- The radial majorant. -/
theorem strictMonoOn_radial :
    StrictMonoOn (fun x : ℝ ↦ 16 * x ^ 4 - 64 * x ^ 3 + 72 * x ^ 2) (Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ 16 * x ^ 4 - 64 * x ^ 3 + 72 * x ^ 2)
      (16 * x * (2 * x - 3) ^ 2) x := by
    intro x
    have h := (((hasDerivAt_pow 4 x).const_mul 16).sub ((hasDerivAt_pow 3 x).const_mul 64)).add
      ((hasDerivAt_pow 2 x).const_mul 72)
    exact h.congr_deriv (by push_cast; ring)
  have hc : Continuous fun x : ℝ ↦ 16 * x ^ 4 - 64 * x ^ 3 + 72 * x ^ 2 := by fun_prop
  have h1 : StrictMonoOn (fun x : ℝ ↦ 16 * x ^ 4 - 64 * x ^ 3 + 72 * x ^ 2) (Icc 0 (3 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc.continuousOn
      (fun x _ ↦ (hd x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h3 : (2 * x - 3) ^ 2 > 0 := sq_pos_of_neg (by linarith [hx.2])
    exact mul_pos (mul_pos (by norm_num) hx.1) h3
  have h2 : StrictMonoOn (fun x : ℝ ↦ 16 * x ^ 4 - 64 * x ^ 3 + 72 * x ^ 2) (Ici (3 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _) hc.continuousOn
      (fun x _ ↦ (hd x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    have h3 : (2 * x - 3) ^ 2 > 0 := by
      have : 0 < 2 * x - 3 := by linarith
      positivity
    exact mul_pos (mul_pos (by norm_num) (by linarith)) h3
  intro a ha b hb hab
  have h0 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  rcases le_total b (3 / 2) with hb' | hb'
  · exact h1 ⟨ha, hab.le.trans hb'⟩ ⟨hb, hb'⟩ hab
  rcases le_total (3 / 2) a with ha' | ha'
  · exact h2 ha' hb' hab
  rcases ha'.lt_or_eq with ha'' | ha''
  · exact (h1 ⟨ha, ha'⟩ (right_mem_Icc.2 h0) ha'').trans_le
      (h2.monotoneOn self_mem_Ici hb' hb')
  · exact h2 ha''.ge hb' hab
theorem cuspF_ofReal_mul (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    cuspF (t * z) = 16 * (t * ‖z‖) ^ 4 - 64 * t ^ 3 * (z ^ 3).re + 72 * (t * ‖z‖) ^ 2 - 27 := by
  have h1 : ((t : ℂ) * z) ^ 3 = ((t ^ 3 : ℝ) : ℂ) * z ^ 3 := by push_cast; ring
  rw [cuspF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, h1, re_ofReal_mul]
  ring

/-- `F` increases strictly along rays from the origin. -/
theorem cuspF_ray_lt {z : ℂ} (hz : z ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    cuspF (s * z) < cuspF (t * z) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hre : (z ^ 3).re ≤ ‖z‖ ^ 3 := by rw [← norm_pow]; exact re_le_norm _
  have ht : 0 ≤ t := hs.trans hst.le
  have h1 := strictMonoOn_radial (mem_Ici.2 (mul_nonneg hs hr.le)) (mem_Ici.2 (mul_nonneg ht hr.le))
    (mul_lt_mul_of_pos_right hst hr)
  have h2 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs hst.le 3
  have h3 : 0 ≤ (t ^ 3 - s ^ 3) * (‖z‖ ^ 3 - (z ^ 3).re) :=
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hre)
  rw [cuspF_ofReal_mul s hs, cuspF_ofReal_mul t ht]
  simp only [mul_pow] at h1 ⊢
  nlinarith
theorem cuspF_ray_le (z : ℂ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cuspF (s * z) ≤ cuspF (t * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero, mul_zero]
  rcases hst.lt_or_eq with h | rfl
  · exact (cuspF_ray_lt hz hs h).le
  · exact le_rfl
theorem cuspF_zero : cuspF 0 = -27 := by simp [cuspF]

theorem cuspF_pos_of_five_le {z : ℂ} (hz : 5 ≤ ‖z‖) : 0 < cuspF z := by
  have hre : (z ^ 3).re ≤ ‖z‖ ^ 3 := by rw [← norm_pow]; exact re_le_norm _
  have h1 := strictMonoOn_radial.monotoneOn (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 5))
    (mem_Ici.2 (norm_nonneg z)) hz
  rw [cuspF]
  nlinarith
theorem isPreconnected_cuspF_neg : IsPreconnected {z | cuspF z < 0} := by
  have h : StarConvex ℝ (0 : ℂ) {z | cuspF z < 0} := by
    refine starConvex_zero_iff.2 fun z hz t ht0 ht1 ↦ ?_
    have := cuspF_ray_le z ht0 ht1
    rw [ofReal_one, one_mul] at this
    rw [mem_ofPred_eq, Complex.real_smul]
    exact this.trans_lt hz
  have h0 : (0 : ℂ) ∈ {z | cuspF z < 0} := by
    rw [mem_ofPred_eq, cuspF_zero]; norm_num
  exact (h.isPathConnected h0).isConnected.isPreconnected
theorem isPreconnected_cuspF_pos : IsPreconnected {z | 0 < cuspF z} := by
  have hsub : sphere (0 : ℂ) 5 ⊆ {z | 0 < cuspF z} := fun z hz ↦
    cuspF_pos_of_five_le (mem_sphere_zero_iff_norm.1 hz).ge
  have hsph : IsPreconnected (sphere (0 : ℂ) 5) :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 5)
  have h5 : (5 : ℂ) ∈ sphere (0 : ℂ) 5 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_ofNat]
  refine isPreconnected_of_forall (5 : ℂ) fun z hz ↦ ?_
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [mem_ofPred_eq, cuspF_zero] at hz
    norm_num at hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set T : ℝ := 5 / ‖z‖ with hT
  have hT0 : 0 < T := by positivity
  have hTz : (T : ℂ) * z ∈ sphere (0 : ℂ) 5 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0,
      hT, div_mul_cancel₀ _ hr.ne']
  have hseg : (fun t : ℝ ↦ (t : ℂ) * z) '' uIcc 1 T ⊆ {z | 0 < cuspF z} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total 1 T with h | h
    · rw [uIcc_of_le h] at ht
      have := cuspF_ray_le z zero_le_one ht.1
      rw [ofReal_one, one_mul] at this
      exact lt_of_lt_of_le hz this
    · rw [uIcc_of_ge h] at ht
      exact (hsub hTz).trans_le (cuspF_ray_le z hT0.le ht.1)
  refine ⟨sphere (0 : ℂ) 5 ∪ (fun t : ℝ ↦ (t : ℂ) * z) '' uIcc 1 T, union_subset hsub hseg,
    Or.inl h5, Or.inr ⟨1, left_mem_uIcc, by simp⟩, ?_⟩
  exact hsph.union ((T : ℂ) * z) hTz ⟨T, right_mem_uIcc, rfl⟩
    (isPreconnected_uIcc.image _ (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * z).continuousOn)

/-! ### Injectivity -/

theorem injOn_cuspG : InjOn cuspG (closedBall 0 1) := by
  intro a ha b hb h
  rw [mem_closedBall_zero_iff] at ha hb
  by_contra hab
  have h1 : a - b = -((conj (a - b)) * conj (a + b)) / 2 := by
    rw [cuspG, cuspG] at h
    rw [map_sub, map_add]
    linear_combination h
  have h2 := congrArg norm h1
  rw [norm_div, norm_neg, norm_mul, norm_conj, norm_conj, Complex.norm_two] at h2
  have h3 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have h4 : ‖a + b‖ = 2 := by
    have : ‖a - b‖ * ‖a + b‖ = ‖a - b‖ * 2 := by linarith
    exact mul_left_cancel₀ h3.ne' this
  have h5 := parallelogram_law_with_norm ℝ a b
  rw [h4] at h5
  have h6 : ‖a‖ * ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a]
  have h7 : ‖b‖ * ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b]
  nlinarith [mul_pos h3 h3]
theorem injOn_cuspPhi : InjOn cuspPhi {ξ | 1 ≤ ‖ξ‖} := by
  intro a ha b hb h
  rw [mem_ofPred_eq] at ha hb
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_le ha)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hb)
  by_contra hab
  have h1 : (a - b) * (2 * a ^ 2 * b ^ 2) = (a - b) * (a + b) := by
    rw [cuspPhi, cuspPhi] at h
    field_simp at h
    linear_combination h
  have h2 := congrArg norm (mul_left_cancel₀ (sub_ne_zero.2 hab) h1)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_two] at h2
  have h3 := norm_add_le a b
  have h4 : ‖a‖ = 1 := by
    have h5 : ‖a‖ ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      nlinarith [one_le_pow₀ (n := 2) hb, mul_le_mul_of_nonneg_left ha (norm_nonneg a)]
    have h6 : ‖b‖ ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      nlinarith [one_le_pow₀ (n := 2) ha, mul_le_mul_of_nonneg_left hb (norm_nonneg b)]
    by_contra h7
    have h8 : 1 < ‖a‖ := lt_of_le_of_ne ha (Ne.symm h7)
    have h9 : ‖a‖ < ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      nlinarith [one_le_pow₀ (n := 2) hb, mul_lt_mul_of_pos_left h8 (one_pos.trans h8)]
    linarith
  have h5 : ‖b‖ = 1 := by
    rw [h4, one_pow, mul_one] at h2
    nlinarith
  have h6 : ‖a + b‖ = 2 := by rw [← h2, h4, h5]; norm_num
  have h7 := parallelogram_law_with_norm ℝ a b
  rw [h6, h4, h5] at h7
  have h8 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact hab (sub_eq_zero.1 (norm_eq_zero.1 h8))
theorem cuspPhi_eq_cuspG {ξ : ℂ} (h : ‖ξ‖ = 1) : cuspPhi ξ = cuspG ξ := by
  rw [cuspPhi, cuspG, inv_eq_conj h]

/-! ### Derivatives -/

/-- The real derivative of `G`. -/
@[expose] noncomputable def cuspDG (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + conj a • (conjCLE : ℂ →L[ℝ] ℂ)

theorem cuspDG_apply (a h : ℂ) : cuspDG a h = h + conj a * conj h := by
  simp [cuspDG]

theorem hasStrictFDerivAt_cuspG (a : ℂ) : HasStrictFDerivAt cuspG (cuspDG a) a := by
  have h1 : HasStrictFDerivAt (fun z : ℂ ↦ conj z) (conjCLE : ℂ →L[ℝ] ℂ) a :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasStrictFDerivAt
  have h2 := (hasStrictFDerivAt_id (𝕜 := ℝ) a).add ((h1.mul h1).const_mul (2 : ℂ)⁻¹)
  have h3 : cuspG = fun z ↦ z + (2 : ℂ)⁻¹ * (conj z * conj z) := by
    funext z; rw [cuspG]; ring
  rw [h3]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [cuspDG]
  ring

theorem det_cuspDG (a : ℂ) : (cuspDG a).det = 1 - ‖a‖ ^ 2 := by
  have h : (cuspDG a).det = LinearMap.det (cuspDG a : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [h, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe, cuspDG_apply,
    map_one, mul_one, conj_I, mul_neg, Matrix.cons_val_fin_one]
  rw [Complex.sq_norm, normSq_apply]
  simp
  ring

theorem map_nhds_cuspG {a : ℂ} (ha : ‖a‖ < 1) : map cuspG (𝓝 a) = 𝓝 (cuspG a) := by
  refine (hasStrictFDerivAt_cuspG a).map_nhds_eq_of_surj ?_
  refine LinearMap.range_eq_top.2 fun k ↦ ?_
  have h1 : (1 - ‖a‖ ^ 2 : ℝ) ≠ 0 := by
    have : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
    linarith
  have h2 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
  refine ⟨(k - conj a * conj k) / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ), ?_⟩
  have h3 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
    push_cast; rw [mul_conj']
  change cuspDG a _ = k
  rw [cuspDG_apply, map_div₀, conj_ofReal, map_sub, map_mul, conj_conj, conj_conj,
    ← mul_div_assoc, ← add_div, div_eq_iff h2, h3]
  ring

theorem hasStrictDerivAt_cuspPhi {ξ : ℂ} (hξ : ξ ≠ 0) :
    HasStrictDerivAt cuspPhi (1 - ξ⁻¹ ^ 3) ξ := by
  have h := (hasStrictDerivAt_id ξ).add (((hasStrictDerivAt_inv hξ).pow 2).div_const 2)
  exact h.congr_deriv (by
    push_cast
    field_simp
    ring)

theorem map_nhds_cuspPhi {ξ : ℂ} (hξ : 1 < ‖ξ‖) : map cuspPhi (𝓝 ξ) = 𝓝 (cuspPhi ξ) := by
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (one_pos.trans hξ)
  refine (hasStrictDerivAt_cuspPhi hξ0).map_nhds_eq (sub_ne_zero.2 fun h ↦ ?_)
  have h1 := congrArg norm h
  rw [norm_one, norm_pow, norm_inv] at h1
  have h2 : ‖ξ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hξ
  exact absurd h1.symm (pow_lt_one₀ (inv_nonneg.2 (norm_nonneg _)) h2 three_ne_zero).ne

/-! ### The images -/

theorem cuspF_cuspG_nonpos {a : ℂ} (ha : ‖a‖ ≤ 1) : cuspF (cuspG a) ≤ 0 := by
  have hre : (a ^ 3).re ≤ ‖a‖ ^ 3 := by rw [← norm_pow]; exact re_le_norm _
  rw [cuspF_cuspG]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  have h0 := norm_nonneg a
  nlinarith [pow_le_one₀ (n := 2) h0 ha, pow_le_one₀ (n := 3) h0 ha, pow_le_one₀ (n := 4) h0 ha]

theorem cuspF_cuspG_neg {a : ℂ} (ha : ‖a‖ < 1) : cuspF (cuspG a) < 0 := by
  have hre : (a ^ 3).re ≤ ‖a‖ ^ 3 := by rw [← norm_pow]; exact re_le_norm _
  have h0 := norm_nonneg a
  rw [cuspF_cuspG]
  refine mul_neg_of_pos_of_neg ?_ ?_
  · have : ‖a‖ ^ 2 < 1 := pow_lt_one₀ h0 ha two_ne_zero
    have : ‖a‖ ^ 2 - 1 ≠ 0 := by intro h; linarith
    positivity
  · nlinarith [pow_le_one₀ (n := 2) h0 ha.le, pow_lt_one₀ h0 ha (n := 3) three_ne_zero,
      pow_le_one₀ (n := 4) h0 ha.le]

theorem cuspF_cuspG_circle {a : ℂ} (ha : ‖a‖ = 1) : cuspF (cuspG a) = 0 := by
  rw [cuspF_cuspG, ha]; ring

theorem cuspF_cuspPhi_pos {ξ : ℂ} (hξ : 1 < ‖ξ‖) : 0 < cuspF (cuspPhi ξ) := by
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (one_pos.trans hξ)
  have hre : (ξ ^ 3).re ≤ ‖ξ‖ ^ 3 := by rw [← norm_pow]; exact re_le_norm _
  rw [cuspF_cuspPhi hξ0]
  set r := ‖ξ‖ with hr
  have h1 : 0 < r ^ 2 - 1 := by nlinarith
  have h2 : 2 * ξ ^ 2 - ξ * conj ξ ^ 2 - conj ξ ≠ 0 := by
    intro h
    have h3 : 2 * ξ ^ 2 = ((r ^ 2 + 1 : ℝ) : ℂ) * conj ξ := by
      have h4 : (r : ℂ) ^ 2 = ξ * conj ξ := (mul_conj' ξ).symm
      push_cast
      rw [h4]
      linear_combination h
    have h5 := congrArg norm h3
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_two, Complex.norm_real, norm_conj, ← hr,
      Real.norm_eq_abs, abs_of_pos (by positivity)] at h5
    have h6 : r * (r - 1) ^ 2 = 0 := by linear_combination -h5
    have h7 : 0 < r * (r - 1) ^ 2 := by
      have : 0 < r - 1 := by linarith
      positivity
    linarith
  have h3 : 0 < 16 * r ^ 8 - 8 * r ^ 6 - 4 * (ξ ^ 3).re - 3 * r ^ 4 - r ^ 2 := by
    have h4 : r ^ 2 ≤ r ^ 8 := pow_le_pow_right₀ hξ.le (by norm_num)
    have h5 : r ^ 3 < r ^ 8 := pow_lt_pow_right₀ hξ (by norm_num)
    have h6 : r ^ 4 ≤ r ^ 8 := pow_le_pow_right₀ hξ.le (by norm_num)
    have h7 : r ^ 6 ≤ r ^ 8 := pow_le_pow_right₀ hξ.le (by norm_num)
    linarith
  have h8 : 0 < ‖2 * ξ ^ 2 - ξ * conj ξ ^ 2 - conj ξ‖ := norm_pos_iff.2 h2
  have h9 : 0 < r := by linarith
  positivity

/-- The image of the open disc is `{F < 0}`. -/
theorem cuspG_image_ball : cuspG '' ball 0 1 = {z | cuspF z < 0} := by
  have hsub : cuspG '' ball 0 1 ⊆ {z | cuspF z < 0} := by
    rintro _ ⟨a, ha, rfl⟩
    exact cuspF_cuspG_neg (mem_ball_zero_iff.1 ha)
  have hopen : IsOpen (cuspG '' ball 0 1) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_nhds_cuspG (mem_ball_zero_iff.1 ha)]
    exact image_mem_map (isOpen_ball.mem_nhds ha)
  refine hsub.antisymm (isPreconnected_cuspF_neg.subset_of_closure_inter_subset hopen
    ⟨0, ?_, 0, mem_ball_self one_pos, by simp [cuspG]⟩ ?_)
  · rw [mem_ofPred_eq, cuspF_zero]; norm_num
  rintro z ⟨hz, hF⟩
  have hcl : closure (cuspG '' ball 0 1) ⊆ cuspG '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image continuous_cuspG).isClosed
  obtain ⟨a, ha, rfl⟩ := hcl hz
  rw [mem_closedBall_zero_iff] at ha
  rcases ha.lt_or_eq with h | h
  · exact ⟨a, mem_ball_zero_iff.2 h, rfl⟩
  · rw [mem_ofPred_eq, cuspF_cuspG_circle h] at hF
    exact absurd hF (lt_irrefl _)

/-- The image of the closed disc is `{F ≤ 0}`. -/
theorem cuspG_image_closedBall : cuspG '' closedBall 0 1 = {z | cuspF z ≤ 0} := by
  apply subset_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact cuspF_cuspG_nonpos (mem_closedBall_zero_iff.1 ha)
  intro z hz
  have h1 : z ∈ closure {w | cuspF w < 0} := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact subset_closure (by rw [mem_ofPred_eq, cuspF_zero]; norm_num)
    have hγ : Continuous fun t : ℝ ↦ (t : ℂ) * z := by fun_prop
    have h2 : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
      have h := (hγ.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [ofReal_one, one_mul] at h
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have := cuspF_ray_lt hz0 ht.1.le ht.2
    rw [ofReal_one, one_mul] at this
    exact this.trans_le hz
  rw [← cuspG_image_ball] at h1
  exact closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image continuous_cuspG).isClosed h1

/-- The image of the exterior of the disc is `{F > 0}`. -/
theorem cuspPhi_image_ext : cuspPhi '' {ξ | 1 < ‖ξ‖} = {z | 0 < cuspF z} := by
  have hsub : cuspPhi '' {ξ | 1 < ‖ξ‖} ⊆ {z | 0 < cuspF z} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact cuspF_cuspPhi_pos hξ
  have hopen : IsOpen (cuspPhi '' {ξ | 1 < ‖ξ‖}) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [← map_nhds_cuspPhi hξ]
    exact image_mem_map ((isOpen_lt continuous_const continuous_norm).mem_nhds hξ)
  have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by rw [Complex.norm_two]; norm_num
  refine hsub.antisymm (isPreconnected_cuspF_pos.subset_of_closure_inter_subset hopen
    ⟨cuspPhi 2, cuspF_cuspPhi_pos h2, 2, h2, rfl⟩ ?_)
  rintro z ⟨hz, hF⟩
  set K : Set ℂ := closedBall 0 (‖z‖ + 2) ∩ {ξ | 1 ≤ ‖ξ‖} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKim : IsCompact (cuspPhi '' K) := by
    refine hKc.image_of_continuousOn (continuousOn_cuspPhi.mono fun ξ hξ ↦ ?_)
    exact norm_pos_iff.1 (one_pos.trans_le hξ.2)
  have hcl : z ∈ cuspPhi '' K := by
    refine hKim.isClosed.closure_subset (mem_closure_iff.2 fun V hV hzV ↦ ?_)
    obtain ⟨w, ⟨hwV, hwn⟩, ξ, hξ, rfl⟩ := mem_closure_iff.1 hz (V ∩ ball z (1 / 2))
      (hV.inter isOpen_ball) ⟨hzV, mem_ball_self (by norm_num)⟩
    refine ⟨cuspPhi ξ, hwV, ξ, ⟨?_, (show 1 < ‖ξ‖ from hξ).le⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have h3 : ‖cuspPhi ξ‖ ≤ ‖z‖ + 1 / 2 := by
      rw [mem_ball, dist_eq_norm] at hwn
      linarith [norm_sub_norm_le (cuspPhi ξ) z]
    have h4 : ‖ξ⁻¹ ^ 2 / 2‖ ≤ 1 / 2 := by
      rw [norm_div, norm_pow, norm_inv, Complex.norm_two]
      have : ‖ξ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (show 1 < ‖ξ‖ from hξ).le
      have := pow_le_one₀ (n := 2) (inv_nonneg.2 (norm_nonneg ξ)) this
      linarith
    have h5 : ‖ξ‖ ≤ ‖cuspPhi ξ‖ + ‖ξ⁻¹ ^ 2 / 2‖ := by
      have := norm_sub_le (cuspPhi ξ) (ξ⁻¹ ^ 2 / 2)
      rwa [cuspPhi, add_sub_cancel_right] at this
    linarith
  obtain ⟨ξ, hξ, rfl⟩ := hcl
  rcases (show 1 ≤ ‖ξ‖ from hξ.2).lt_or_eq with h | h
  · exact ⟨ξ, h, rfl⟩
  · rw [mem_ofPred_eq, cuspPhi_eq_cuspG h.symm, cuspF_cuspG_circle h.symm] at hF
    exact absurd hF (lt_irrefl _)

theorem deltoid_eq : deltoid = {z | cuspF z ≤ 0} := by
  have h : deltoid = (cuspPhi '' {ξ | 1 < ‖ξ‖})ᶜ := rfl
  rw [h, cuspPhi_image_ext]
  ext z
  rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, not_lt]

theorem deltoid_eq_image : deltoid = cuspG '' closedBall 0 1 := by
  rw [deltoid_eq, cuspG_image_closedBall]

theorem isCompact_deltoid : IsCompact deltoid :=
  deltoid_eq_image ▸ (isCompact_closedBall _ _).image continuous_cuspG

theorem deltoid_subset : deltoid ⊆ closedBall 0 2 := by
  rw [deltoid_eq]
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra h
  rw [not_le] at h
  have hre : (z ^ 3).re ≤ ‖z‖ ^ 3 := by rw [← norm_pow]; exact re_le_norm _
  have h1 := strictMonoOn_radial (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 2))
    (mem_Ici.2 (norm_nonneg z)) h
  rw [mem_ofPred_eq, cuspF] at hz
  nlinarith

end AKMW.Examples

end
