module

public import AKMW.Lib.Dbar.Hormander
public import AKMW.Lib.Limit.Support
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# The proof of `lem:horm` for smooth weights, as printed (1396-1412)

For smooth `Φ`, with `⟨f, g⟩_Φ = ∫ f conj(g) e^{-Φ} dA` and `D_Φ = -∂ + ∂Φ`: `D_Φ` is the formal
adjoint of `∂̄`, `[∂̄, D_Φ] = Δ₀Φ / 4`, the lower bound for `‖D_Φ v‖_Φ²`, the Cauchy-Schwarz bound, and
the solution given by the representation theorem.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Distributions

public section

namespace AKMW.Dbar

variable {P : ℂ → ℝ} {f g h u v w : ℂ → ℂ} {a : ℝ} {K U : Set ℂ}

/-- The inner product `⟨f, g⟩_Φ` of `L²(e^{-Φ} dA)` (1396). -/
@[expose] noncomputable def ipW (P : ℂ → ℝ) (f g : ℂ → ℂ) : ℂ :=
  ∫ z, f z * conj (g z) * (Real.exp (-P z) : ℂ) ∂area

/-- The norm `‖f‖_Φ` of `L²(e^{-Φ} dA)` (1396-1397). -/
@[expose] noncomputable def normW (P : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  Real.sqrt (∫ z, ‖f z‖ ^ 2 * Real.exp (-P z) ∂area)

theorem normW_nonneg (P : ℂ → ℝ) (f : ℂ → ℂ) : 0 ≤ normW P f := Real.sqrt_nonneg _

theorem normW_sq (P : ℂ → ℝ) (f : ℂ → ℂ) :
    normW P f ^ 2 = ∫ z, ‖f z‖ ^ 2 * Real.exp (-P z) ∂area :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)

/-- `D_Φ = -∂ + ∂Φ` is the formal adjoint of `∂̄` (1398): `⟨∂̄w, v⟩_Φ = ⟨w, D_Φ v⟩_Φ`. -/
theorem ipW_dbar (hP : ContDiff ℝ 2 P) (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) : ipW P (dbar w) v = ipW P w (adj P v) := by
  have hcc : HasCompactSupport fun z ↦ conj (v z) :=
    hc.comp_left (g := fun x : ℂ ↦ conj x) (by simp)
  have h := integral_mul_dbar (f := fun z ↦ conj (v z) * (Real.exp (-P z) : ℂ)) (g := w)
    (((contDiff_conj hv).mul (contDiff_ofReal hP.neg.exp)).of_le (by norm_num)) hw hcc.mul_right
  rw [ipW, ipW, integral_area_complex, integral_area_complex]
  congr 1
  calc _ = ∫ z, conj (v z) * (Real.exp (-P z) : ℂ) * dbar w z :=
        integral_congr_ae (.of_forall fun z ↦ by simp only; ring)
    _ = _ := by
        rw [h, ← integral_neg]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [dbar_conj_mul_exp_neg hP hv]; ring

/-- `[∂̄, D_Φ] = Δ₀Φ / 4` (1399). -/
theorem dbar_adj_sub (hP : ContDiff ℝ 2 P) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    dbar (adj P v) z - adj P (dbar v) z =
      ((Laplacian.laplacian P : ℂ → ℝ) z / 4 : ℂ) * v z := by
  have hp : ContDiff ℝ 2 fun w ↦ (P w : ℂ) := contDiff_ofReal hP
  have d1 : DifferentiableAt ℝ (dz v) z :=
    (contDiff_dz (m := 1) hv (by norm_num)).differentiable one_ne_zero z
  have d2 : DifferentiableAt ℝ (dz fun w ↦ (P w : ℂ)) z :=
    (contDiff_dz (m := 1) hp (by norm_num)).differentiable one_ne_zero z
  have d3 := hv.differentiable two_ne_zero z
  have e : dbar (adj P v) z = -dbar (dz v) z + (dbar (dz fun w ↦ (P w : ℂ)) z * v z +
      dz (fun w ↦ (P w : ℂ)) z * dbar v z) := by
    have h1 : adj P v = fun w ↦ (-1) * dz v w + dz (fun w ↦ (P w : ℂ)) w * v w := by
      funext w; simp [adj]
    have d4 : DifferentiableAt ℝ (fun w ↦ (-1 : ℂ) * dz v w) z := d1.const_mul _
    have d5 : DifferentiableAt ℝ (fun w ↦ dz (fun w ↦ (P w : ℂ)) w * v w) z := d2.mul d3
    rw [h1, dbar_add d4 d5, dbar_const_mul _ d1, dbar_mul d2 d3]
    ring
  rw [e, adj, dbar_dz hv, dz_dbar hv, dbar_dz hp, laplacian_ofReal hP]
  ring

/-- The identity and the lower bound for `‖D_Φ v‖_Φ²` (1401-1405). -/
theorem normW_adj_sq (hP : ContDiff ℝ 2 P) (h0 : ∀ z, 0 ≤ (Laplacian.laplacian P : ℂ → ℝ) z)
    (hK : MeasurableSet K) (ha : ∀ z ∈ K, a ≤ (Laplacian.laplacian P : ℂ → ℝ) z)
    (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    normW P (adj P v) ^ 2 = normW P (dbar v) ^ 2 + 1 / 4 *
        ∫ z, ‖v z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (-P z) ∂area ∧
      a / 4 * ∫ z in K, ‖v z‖ ^ 2 * Real.exp (-P z) ∂area ≤ normW P (adj P v) ^ 2 := by
  have h1 := integral_normSq_adj hP hv hc
  have e1 : normW P (adj P v) ^ 2 = normW P (dbar v) ^ 2 + 1 / 4 *
      ∫ z, ‖v z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (-P z) ∂area := by
    rw [normW_sq, normW_sq, integral_area_real, integral_area_real, integral_area_real, h1]
    ring
  refine ⟨e1, ?_⟩
  have cE : Continuous fun z ↦ Real.exp (-P z) := Real.continuous_exp.comp hP.continuous.neg
  have hs := hasCompactSupport_normSq hc
  have i1 : Integrable (fun z ↦ ‖v z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z *
      Real.exp (-P z)) area :=
    (((hv.continuous.norm.pow 2).mul (continuous_laplacian_real hP)).mul
      cE).integrable_of_hasCompactSupport hs.mul_right.mul_right
  have i2 : Integrable (fun z ↦ ‖v z‖ ^ 2 * Real.exp (-P z)) area :=
    ((hv.continuous.norm.pow 2).mul cE).integrable_of_hasCompactSupport hs.mul_right
  have h2 : a * ∫ z in K, ‖v z‖ ^ 2 * Real.exp (-P z) ∂area ≤
      ∫ z, ‖v z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (-P z) ∂area := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (i2.const_mul a).integrableOn i1.integrableOn hK
      fun z hz ↦ ?_).trans (setIntegral_le_integral i1 (.of_forall fun z ↦ ?_))
    · calc a * (‖v z‖ ^ 2 * Real.exp (-P z)) = ‖v z‖ ^ 2 * a * Real.exp (-P z) := by ring
        _ ≤ _ := by gcongr; exact ha z hz
    · have := h0 z; simp only [Pi.zero_apply]; positivity
  have h3 := sq_nonneg (normW P (dbar v))
  rw [e1]; linarith

/-- Cauchy-Schwarz for `⟨h, v⟩_Φ`, `h = 0` off `K`. -/
theorem norm_ipW_le (hP : Continuous P) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hK : MeasurableSet K) (hhK : ∀ z ∉ K, h z = 0) (hv : Continuous v)
    (hc : HasCompactSupport v) :
    ‖ipW P h v‖ ≤ normW P h * Real.sqrt (∫ z in K, ‖v z‖ ^ 2 * Real.exp (-P z) ∂area) := by
  have cE : Continuous fun z ↦ Real.exp (-P z / 2) :=
    Real.continuous_exp.comp (hP.neg.div_const 2)
  have hE : ∀ z, Real.exp (-P z / 2) * Real.exp (-P z / 2) = Real.exp (-P z) := fun z ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have m : ∀ {k : ℂ → ℂ}, Continuous k → HasCompactSupport k →
      MemLp (fun z ↦ ‖k z‖ * Real.exp (-P z / 2)) (ENNReal.ofReal 2) area := fun hk hkc ↦
    (hk.norm.mul cE).memLp_of_hasCompactSupport hkc.norm.mul_right
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := area) Real.HolderConjugate.two_two
    (.of_forall fun z ↦ by simp only [Pi.zero_apply]; positivity)
    (.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) z)
    (m hh hhc) ((m hv hc).indicator hK.nullMeasurableSet)
  have e1 : ∫ z, (‖h z‖ * Real.exp (-P z / 2)) ^ (2 : ℝ) ∂area =
      ∫ z, ‖h z‖ ^ 2 * Real.exp (-P z) ∂area :=
    integral_congr_ae (.of_forall fun z ↦ by
      simp only [Real.rpow_two, ← hE z]; ring)
  have e2 : ∫ z, (K.indicator (fun z ↦ ‖v z‖ * Real.exp (-P z / 2)) z) ^ (2 : ℝ) ∂area =
      ∫ z in K, ‖v z‖ ^ 2 * Real.exp (-P z) ∂area := by
    rw [← integral_indicator hK]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz, Real.rpow_two, ← hE z]; ring
    · simp [indicator_of_notMem hz]
  rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
  refine le_trans ?_ h1
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (.of_forall fun z ↦ ?_)))
  by_cases hz : z ∈ K
  · simp only [indicator_of_mem hz, norm_mul, RCLike.norm_conj, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← hE z]; ring
  · simp [hhK z hz]

/-- `|⟨h, v⟩_Φ| ≤ 2 a^{-1/2} ‖h‖_Φ ‖D_Φ v‖_Φ` (1406-1407). -/
theorem norm_ipW_le_normW_adj (hP : ContDiff ℝ 2 P)
    (h0 : ∀ z, 0 ≤ (Laplacian.laplacian P : ℂ → ℝ) z) (ha0 : 0 < a)
    (ha : ∀ z ∈ tsupport h, a ≤ (Laplacian.laplacian P : ℂ → ℝ) z) (hh : Continuous h)
    (hhc : HasCompactSupport h) (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    ‖ipW P h v‖ ≤ 2 * a ^ (-(1 / 2) : ℝ) * normW P h * normW P (adj P v) := by
  have hK : MeasurableSet (tsupport h) := (isClosed_tsupport h).measurableSet
  have h1 := norm_ipW_le hP.continuous hh hhc hK (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz)
    hv.continuous hc
  have h2 := (normW_adj_sq hP h0 hK ha hv hc).2
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have h3 : Real.sqrt (∫ z in tsupport h, ‖v z‖ ^ 2 * Real.exp (-P z) ∂area) ≤
      2 * (Real.sqrt a)⁻¹ * normW P (adj P v) := by
    refine Real.sqrt_le_iff.2 ⟨by have := normW_nonneg P (adj P v); positivity, ?_⟩
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt ha0.le]
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * a⁻¹)
    calc _ = 4 * a⁻¹ * (a / 4 * ∫ z in tsupport h, ‖v z‖ ^ 2 * Real.exp (-P z) ∂area) := by
          field_simp
      _ ≤ _ := h4
      _ = _ := by ring
  have e : a ^ (-(1 / 2) : ℝ) = (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha0.le, Real.sqrt_eq_rpow]
  rw [e]
  calc _ ≤ _ := h1
    _ ≤ normW P h * (2 * (Real.sqrt a)⁻¹ * normW P (adj P v)) :=
        mul_le_mul_of_nonneg_left h3 (normW_nonneg _ _)
    _ = _ := by ring

/-- "The former identity is precisely `∂̄u = h` in the sense of distributions" (1411-1412). -/
theorem forall_ipW_adj_iff_dbarEq (hP : ContDiff ℝ ∞ P) (hu : LocallyIntegrable u area) :
    (∀ v, ContDiff ℝ ∞ v → HasCompactSupport v → ipW P u (adj P v) = ipW P h v) ↔
      DbarEq u h := by
  have hP2 : ContDiff ℝ 2 P := hP.of_le (by simp)
  have key : ∀ v, ContDiff ℝ ∞ v → (ipW P u (adj P v) = ipW P h v ↔
      -∫ z, u z * dbar (fun w ↦ conj (v w) * (Real.exp (-P w) : ℂ)) z ∂area =
        ∫ z, h z * (conj (v z) * (Real.exp (-P z) : ℂ)) ∂area) := fun v hv ↦ by
    have e1 : ipW P u (adj P v) =
        -∫ z, u z * dbar (fun w ↦ conj (v w) * (Real.exp (-P w) : ℂ)) z ∂area := by
      rw [ipW, ← integral_neg]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [dbar_conj_mul_exp_neg hP2 (hv.of_le (by simp))]; ring
    have e2 : ipW P h v = ∫ z, h z * (conj (v z) * (Real.exp (-P z) : ℂ)) ∂area :=
      integral_congr_ae (.of_forall fun z ↦ by simp only; ring)
    rw [e1, e2]
  constructor
  · refine fun H ↦ ⟨hu, fun φ hφ hφc ↦ ?_⟩
    set v : ℂ → ℂ := fun z ↦ conj (φ z) * (Real.exp (P z) : ℂ) with hv
    have hvs : ContDiff ℝ ∞ v := (contDiff_conj hφ).mul (contDiff_ofReal hP.exp)
    have hvc : HasCompactSupport v :=
      (hφc.comp_left (g := fun x : ℂ ↦ conj x) (by simp)).mul_right
    have e : (fun w ↦ conj (v w) * (Real.exp (-P w) : ℂ)) = φ := by
      funext z
      simp only [hv, map_mul, conj_conj, conj_ofReal]
      rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
        mul_one]
    have h1 := (key v hvs).1 (H v hvs hvc)
    rw [e] at h1
    rw [h1]
    exact integral_congr_ae (.of_forall fun z ↦ congrArg (h z * ·) (congrFun e z))
  · intro H v hv hvc
    exact (key v hv).2 (H.2 _ ((contDiff_conj hv).mul (contDiff_ofReal hP.neg.exp))
      (hvc.comp_left (g := fun x : ℂ ↦ conj x) (by simp)).mul_right)

/-- For `C²` weights, pointwise bounds of `Δ₀Φ` are bounds in distributions. -/
theorem laplacianGE_of_forall_le (hP : ContDiff ℝ 2 P)
    (ha : ∀ z ∈ U, a ≤ (Laplacian.laplacian P : ℂ → ℝ) z) : LaplacianGE P (fun _ ↦ a) U := by
  intro φ hφ hc hs h0
  have h := ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume)
    (Ω := (⊤ : Opens ℂ)) hP.contDiffOn ⟨φ, hφ, hc, by simp⟩
  have h1 : ∫ z, P z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ z, (Laplacian.laplacian P : ℂ → ℝ) z * φ z := by
    refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_)) (h.trans
      (integral_congr_ae (.of_forall fun z ↦ ?_)))
    · simp only [smul_eq_mul]; exact mul_comm _ _
    · simp only [smul_eq_mul]; exact mul_comm _ _
  rw [integral_area_real, integral_area_real, h1]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((hφ.continuous.integrable_of_hasCompactSupport hc).const_mul a)
    (((continuous_laplacian_real hP).mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left) fun z ↦ ?_) (by positivity)
  by_cases hz : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (ha z (hs hz)) (h0 z)
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The solution for smooth weights (1408-1412): `⟨u, D_Φ v⟩_Φ = ⟨h, v⟩_Φ` for all test functions `v`,
`‖u‖_Φ ≤ 2 a^{-1/2} ‖h‖_Φ`, and `∂̄u = h` in distributions. -/
theorem exists_riesz_solution (hP : ContDiff ℝ ∞ P)
    (h0 : ∀ z, 0 ≤ (Laplacian.laplacian P : ℂ → ℝ) z) (ha0 : 0 < a) (hU : IsOpen U)
    (ha : ∀ z ∈ U, a ≤ (Laplacian.laplacian P : ℂ → ℝ) z) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hsub : tsupport h ⊆ U) :
    ∃ u, (∀ v, ContDiff ℝ ∞ v → HasCompactSupport v → ipW P u (adj P v) = ipW P h v) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-P z)) area ∧
      normW P u ≤ 2 * a ^ (-(1 / 2) : ℝ) * normW P h ∧ DbarEq u h := by
  have hP2 : ContDiff ℝ 2 P := hP.of_le (by simp)
  obtain ⟨u, hu, hue⟩ := exists_dbarEq_of_laplacianGE (.of_continuous hP.continuous)
    (laplacianGE_of_forall_le hP2 fun z _ ↦ h0 z) ha0 hh hhc hU hsub
    (laplacianGE_of_forall_le hP2 ha)
  have cE : Continuous fun z ↦ Real.exp (-P z) := Real.continuous_exp.comp hP.continuous.neg
  have e : ∀ k : ℂ → ℂ, ∀ z, ENNReal.ofReal (‖k z‖ ^ 2 * Real.exp (-P z)) =
      ‖k z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-P z)) := fun k z ↦ by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have ih : Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-P z)) area :=
    ((hh.continuous.norm.pow 2).mul cE).integrable_of_hasCompactSupport
      (hasCompactSupport_normSq hhc).mul_right
  have h1 := ofReal_integral_eq_lintegral_ofReal ih (.of_forall fun z ↦ by
    simp only [Pi.zero_apply]; positivity)
  simp only [e] at h1
  rw [← h1, ← ENNReal.ofReal_mul (by positivity)] at hue
  have iu : Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-P z)) area := by
    refine ⟨(hu.1.aestronglyMeasurable.norm.pow 2).mul cE.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by
      simp only [Pi.zero_apply]; positivity)]
    simp only [e]
    exact hue.trans_lt ENNReal.ofReal_lt_top
  have h2 := ofReal_integral_eq_lintegral_ofReal iu (.of_forall fun z ↦ by
    simp only [Pi.zero_apply]; positivity)
  simp only [e] at h2
  rw [← h2, ← normW_sq, ← normW_sq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hue
  refine ⟨u, (forall_ipW_adj_iff_dbarEq hP hu.1).2 hu, iu, ?_, hu⟩
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow]
  refine abs_le_of_sq_le_sq' ?_ (by have := normW_nonneg P h; positivity) |>.2
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt ha0.le]
  exact hue.trans_eq (by ring)

end AKMW.Dbar

end
