module

public import AKMW.Defs.Transform
public import AKMW.Lib.Dbar.InPN
public import AKMW.Lib.Dbar.PlateArea
public import AKMW.Lib.Dbar.Solve
public import AKMW.Lib.Fourier.Transform
public import AKMW.Lib.Fourier.Core
public import AKMW.Lib.Limit.LimitPotential

/-!
# Approximation by weighted polynomials (`lem:approx`, 1434-1546)

The estimate for one particle number (`approx_of_plate`), and the lemma along any particle numbers
`n j → ∞` (`weighted_approximation_along`).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E : Set ℂ} {p : ℂ} {s θ' R α β K : ℝ} {N : ℕ} {a' : ℂ}
  {χ₀ : ℂ → ℝ} {f : ℂ → ℂ} {S : Set ℝ}

/-- The constant of (1523-1525), independent of `N` and `R`. -/
@[expose] noncomputable def approxConst (K : ℝ) : ℝ :=
  17 ^ 2 * K ^ 2 * Real.exp (2 * transferConst) + 1

theorem approxConst_pos (K : ℝ) : 0 < approxConst K := by unfold approxConst; positivity

theorem enorm_add_sq_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  simpa only [ENNReal.rpow_two, ENNReal.rpow_one] using h

/-- The estimate for one particle number (1520-1546), for every entire function `f`. The polynomial
has degree at most `N - 2`. -/
theorem approx_of_plate (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hN : 0 < N) (hs : 0 < s)
    (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R) (hsub : E ⊆ ball 0 R)
    (hE : LaplacianGE (PsiN Q σ N a' s θ') (E.indicator fun _ ↦ 2) univ)
    (hχ : IsCutoff χ₀ R K) (hf : Differentiable ℂ f) :
    ∃ P : Polynomial ℂ, P.degree < ((N - 1 : ℕ) : WithBot ℕ) ∧
      ∫⁻ z, ‖pull Q N a' s θ' P z - χ₀ z * f z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-PsiN Q σ N a' s θ' z)) ∂area ≤
        ENNReal.ofReal (approxConst K) * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖f z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-PsiN Q σ N a' s θ' z)) ∂area := by
  have hΨ := locBdd_PsiN hset N a' s θ'
  obtain ⟨u, hu, hue⟩ := H.exists_solution hR hΨ hE hsub hχ hf
  obtain ⟨g, hg, hvg⟩ := exists_entire_of_dbarEq (dbarEq_cutoff_sub hf hχ.smooth hχ.compact hu)
  have hvg' : ∀ᵐ z ∂area, (χ₀ z : ℂ) * f z - u z = g z := Potential.ae_area_iff.2 hvg
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-PsiN Q σ N a' s θ' z)) with hw
  have hwm : Measurable w := measurable_exp_neg hΨ
  set A : Set ℂ := {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R} with hA
  -- finiteness of the weighted norms on compact sets
  have hcpt : ∀ k : ℂ → ℂ, Continuous k → ∀ T : Set ℂ, IsCompact T →
      ∫⁻ z in T, ‖k z‖ₑ ^ 2 * w z ∂area < ⊤ := fun k hk T hT ↦ by
    obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn hk.continuousOn
    obtain ⟨M, hM⟩ := hΨ.bdd T hT
    have hb : ∀ z ∈ T, ‖k z‖ₑ ^ 2 * w z ≤
        ENNReal.ofReal C ^ 2 * ENNReal.ofReal (Real.exp M) := fun z hz ↦ by
      refine mul_le_mul' (pow_le_pow_left' ?_ 2) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC z hz)
      · linarith [(abs_le.1 (hM z hz)).1]
    refine (setLIntegral_mono' hT.measurableSet hb).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) hT.measure_lt_top
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) (2 * R)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz ↦ mem_closedBall_zero_iff.2 hz.2
  have hufin : ∫⁻ z, ‖u z‖ₑ ^ 2 * w z ∂area < ⊤ :=
    hue.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcpt f hf.continuous A hAc))
  have hχc : Continuous fun z ↦ (χ₀ z : ℂ) * f z :=
    (continuous_ofReal.comp hχ.smooth.continuous).mul hf.continuous
  have hχfin : ∫⁻ z, ‖(χ₀ z : ℂ) * f z‖ₑ ^ 2 * w z ∂area < ⊤ := by
    have h1 := hcpt _ hχc (closedBall 0 (2 * R)) (isCompact_closedBall _ _)
    rwa [setLIntegral_eq_of_support_subset] at h1
    refine fun z hz ↦ ball_subset_closedBall (hχ.supp (subset_tsupport _ fun h0 ↦ hz ?_))
    simp [h0]
  have hgfin : ∫⁻ z, ‖g z‖ₑ ^ 2 * w z ∂area < ⊤ := by
    calc ∫⁻ z, ‖g z‖ₑ ^ 2 * w z ∂area
        ≤ ∫⁻ z, (2 * (‖(χ₀ z : ℂ) * f z‖ₑ ^ 2 * w z) + 2 * (‖u z‖ₑ ^ 2 * w z)) ∂area := by
          refine lintegral_mono_ae (hvg'.mono fun z hz ↦ ?_)
          rw [← hz, ← mul_add, ← add_mul, ← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          refine (pow_le_pow_left' (enorm_sub_le (a := (χ₀ z : ℂ) * f z) (b := u z)) 2).trans ?_
          exact enorm_add_sq_le _ _
      _ = 2 * ∫⁻ z, ‖(χ₀ z : ℂ) * f z‖ₑ ^ 2 * w z ∂area + 2 * ∫⁻ z, ‖u z‖ₑ ^ 2 * w z ∂area := by
          rw [lintegral_add_left (by have := hχc.measurable; fun_prop),
            lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hχfin,
          ENNReal.mul_lt_top (by simp) hufin⟩
  obtain ⟨P, hP, hPg⟩ := exists_pull_eq hset hN hs hg hgfin
  refine ⟨P, hP, ?_⟩
  calc ∫⁻ z, ‖pull Q N a' s θ' P z - χ₀ z * f z‖ₑ ^ 2 * w z ∂area
      = ∫⁻ z, ‖u z‖ₑ ^ 2 * w z ∂area := by
        refine lintegral_congr_ae (hvg'.mono fun z hz ↦ ?_)
        simp only [hPg z, ← hz, sub_sub_cancel_left, enorm_neg]
    _ ≤ _ := hue
    _ ≤ _ := by
        gcongr
        rw [approxConst]; linarith

/-- `lem:approx` (1434-1448) along any particle numbers `n j → ∞`. -/
theorem weighted_approximation_along {lam : ℕ → ℝ≥0∞} {n : ℕ → ℕ}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {χ : ℝ → ℂ → ℝ} {Cχ : ℝ} (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j : ℕ in atTop, ∀ b : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S →
        ∃ P : Polynomial ℂ, P.degree < n j ∧
          ∫⁻ z, ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P z -
              χ R z * transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
                (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area ≤
            ENNReal.ofReal C * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp
                (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area ∧
          ∫⁻ z, ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P z -
              χ R z * transform S b z‖ₑ ^ 2 *
                MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z
                  ∂area ≤
            ENNReal.ofReal C * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp
                (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area := by
  have hset' : FreeSetting Q σ D ∨ LocalDroplet Q σ D := hset.imp id And.left
  obtain ⟨U, H⟩ := exists_seqData hset' (densityNear_of_setting hset' hp hc) hc hn ha θ hS harea
  -- the closed interval `J` of (1473)
  obtain ⟨x, hx⟩ := hS.interior
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  set α := x - ε / 2 with hα
  set β := x + ε / 2 with hβ
  have hαβ : α < β := by rw [hα, hβ]; linarith
  have hJ : Icc α β ⊆ S := fun t ht ↦ by
    refine interior_subset (hεS ?_)
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hl := sub_pos.2 hαβ
  refine ⟨approxConst Cχ, approxConst_pos _,
    max (2 * (|α| + |β|) + 1) (4 * Real.pi / (β - α)), lt_max_of_lt_left (by positivity),
    fun R hR ↦ ?_⟩
  have hR1 : 2 * (|α| + |β|) < R := by linarith [(le_max_left _ _).trans hR]
  have hR2 : 4 * Real.pi ≤ (β - α) * R := by
    have := (div_le_iff₀ hl).1 ((le_max_right _ _).trans hR); linarith
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR1
  obtain ⟨h1, h2, h3, h4, h5⟩ := hχ R hR0
  have hcut : IsCutoff (χ R) R Cχ := ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [eventually_plate hset' H hαβ hJ hR1, hn.eventually (eventually_gt_atTop 0)]
    with j hj hN b hb hbc hbs
  have hs := scale_pos hc hN
  have hbm : Measurable b := hb.continuous.measurable
  have hfd : Differentiable ℂ (transform S b) :=
    Fourier.differentiable_transform hbm (Fourier.gaussSq_lt_top hS
      (Fourier.bnormSq_lt_top_of_compactSupport hS.closed.measurableSet 1 hb.continuous hbc hbs))
  obtain ⟨P, hP, hPe⟩ := approx_of_plate hset' hN hs hj.1 hR2
    (inter_subset_right.trans (rect_subset_ball hR1)) hj.2 hcut hfd
  refine ⟨P, hP.trans_le (by exact_mod_cast Nat.sub_le _ _), hPe, le_trans ?_ hPe⟩
  exact lintegral_mono_ae ((ae_MN_le hset' (n j) (hset.imp id fun h ↦ h.2 j) (a j) hs.ne'
    (θ j)).mono fun z hz ↦ mul_le_mul' le_rfl hz)

end AKMW.Dbar

end
