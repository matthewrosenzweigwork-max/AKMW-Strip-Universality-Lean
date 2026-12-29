module

public import AKMW.Lib.Dbar.Approx

/-!
# Displayed steps of the proof of `lem:approx` (1463-1466, 1497-1502, 1521-1533)

The kernel identity in its printed form, the bound of `b_{N,R}` by the double integral over
`J × [-R/2, R/2]`, the three inequalities for the solution `u_{N,R}`, and the finiteness of the weighted
norm of `h_{N,R} = χ_R f - u_{N,R}` in both printed forms. The last two theorems give the displays in
the setting of the lemma, with the constants written out; they do not depend on `N` or `R`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E : Set ℂ} {p z w : ℂ} {s θ' R α β K : ℝ} {N : ℕ}
  {a' : ℂ} {Ψ χ₀ : ℂ → ℝ} {f u : ℂ → ℂ} {S : Set ℝ}

/-! ### The identity (1463-1466) -/

/-- (1463-1466): `log (1 + R²/|z-w|²) = log (1 + |z-w|²/R²) - 2 log (|z-w|/R)` for `z ≠ w`. -/
theorem log_one_add_div_sq (hR : 0 < R) (hzw : z ≠ w) :
    Real.log (1 + R ^ 2 / ‖z - w‖ ^ 2) =
      Real.log (1 + ‖z - w‖ ^ 2 / R ^ 2) - 2 * Real.log (‖z - w‖ / R) := by
  have h : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have h1 : 1 + R ^ 2 / ‖z - w‖ ^ 2 = (1 + ‖z - w‖ ^ 2 / R ^ 2) / (‖z - w‖ / R) ^ 2 := by
    field_simp; ring
  rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow]
  norm_num

/-- The same identity for the kernel of `b_{N,R}`. -/
theorem transferKer_sub_eq (hR : 0 < R) (hzw : z ≠ w) : transferKer R (z - w) =
    Real.log (1 + ‖z - w‖ ^ 2 / R ^ 2) - 2 * Real.log (‖z - w‖ / R) :=
  log_one_add_div_sq hR hzw

/-! ### The double integral (1497-1502) -/

/-- The change of variables `t = (v - y) / R` (1503) for `v ↦ log (1 + R²/(y-v)²)`. -/
theorem integral_log_scaled (hR : 0 < R) (y : ℝ) :
    Integrable (fun v : ℝ ↦ Real.log (1 + R ^ 2 / (y - v) ^ 2)) ∧
      ∫ v : ℝ, Real.log (1 + R ^ 2 / (y - v) ^ 2) = R * ∫ t : ℝ, Real.log (1 + 1 / t ^ 2) := by
  have h0 : ∀ v : ℝ, 0 ≤ Real.log (1 + R ^ 2 / (y - v) ^ 2) := fun v ↦ Real.log_nonneg (by
    have : 0 ≤ R ^ 2 / (y - v) ^ 2 := by positivity
    linarith)
  have hm : Measurable fun v : ℝ ↦ Real.log (1 + R ^ 2 / (y - v) ^ 2) := by fun_prop
  have h1 := lintegral_log_scaled hR y
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall h0), h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal (mul_nonneg hR.le transferConst_nonneg), transferConst]

/-- The double integral over `J × [-R/2, R/2]` is the integral over the rectangle. -/
theorem setIntegral_rect_im {g : ℝ → ℝ} (hg : Integrable g) :
    IntegrableOn (fun w : ℂ ↦ g w.im) (rect α β R) ∧ ∫ w in rect α β R, g w.im =
      ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2), g v := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Icc α β ×ˢ Icc (-(R / 2)) (R / 2)) =
      rect α β R := by
    ext z
    simp only [mem_preimage, mem_prod, Complex.measurableEquivRealProd_apply, rect, mem_ofPred_eq]
  have hi : IntegrableOn (fun q : ℝ × ℝ ↦ g q.2) (Icc α β ×ˢ Icc (-(R / 2)) (R / 2))
      (volume.prod volume) := by
    have : IsFiniteMeasure (volume.restrict (Icc α β)) :=
      isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hg.restrict (s := Icc (-(R / 2)) (R / 2))).comp_snd _
  constructor
  · have h := (hmp.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).2 hi
    rw [hpre] at h
    exact h
  · have h := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ ↦ g q.2) (Icc α β ×ˢ Icc (-(R / 2)) (R / 2))
    rw [hpre, Measure.volume_eq_prod, setIntegral_prod _ hi] at h
    exact h

/-- The display (1497-1502) for a set `E ⊆ J + i[-R/2, R/2]`, `J = [α, β]`, of Lebesgue measure at
least `ℓ R / 2`, `ℓ = β - α`. The last conjunct is the finiteness of the integral over `ℝ`. -/
theorem IsPlate.transfer_display (H : IsPlate R α β E) (hE : E ⊆ rect α β R) (z : ℂ) :
    0 ≤ transfer R (unif E) z ∧
    transfer R (unif E) z ≤ 2 / ((β - α) * R) *
      ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2), Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ∧
    2 / ((β - α) * R) *
        ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2), Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ≤
      2 * ∫ t : ℝ, Real.log (1 + 1 / t ^ 2) ∧
    Integrable fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2) := by
  have hR := H.R_pos
  have hl := sub_pos.2 H.lt
  have hlR : 0 < (β - α) * R := by positivity
  obtain ⟨hgi, hgv⟩ := integral_log_scaled hR z.im
  have hg0 : ∀ v : ℝ, 0 ≤ Real.log (1 + R ^ 2 / (z.im - v) ^ 2) := fun v ↦ Real.log_nonneg (by
    have : 0 ≤ R ^ 2 / (z.im - v) ^ 2 := by positivity
    linarith)
  obtain ⟨hri, hrv⟩ := setIntegral_rect_im (α := α) (β := β) (R := R) hgi
  refine ⟨transfer_nonneg _ _ _, ?_, ?_, integrable_log_one_add_inv_sq⟩
  · -- `|z - w| ≥ |y - v|`, `E ⊆ J + i[-R/2, R/2]` and `|E| ≥ ℓ R / 2`
    have h1 : ∀ᵐ w : ℂ, w.im ≠ z.im := by
      have h2 : ∀ᵐ v : ℝ, v ≠ z.im := by simp [ae_iff]
      have h3 : ∀ᵐ q : ℝ × ℝ, q.2 ≠ z.im := Measure.quasiMeasurePreserving_snd.ae h2
      exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h3
    have h2 : ∫ w in E, transferKer R (z - w) ≤
        ∫ w in rect α β R, Real.log (1 + R ^ 2 / (z.im - w.im) ^ 2) := by
      refine (integral_mono_of_nonneg (.of_forall fun w ↦ transferKer_nonneg _ _)
        (hri.mono_set hE) (ae_restrict_of_ae (h1.mono fun w hw ↦ transferKer_le hw))).trans ?_
      exact integral_mono_measure (Measure.restrict_mono hE le_rfl) (.of_forall fun w ↦ hg0 _) hri
    have h3 : (volume.real E)⁻¹ ≤ 2 / ((β - α) * R) := by
      have h4 := inv_anti₀ (by positivity) H.real_le
      rwa [inv_div] at h4
    rw [transfer, integral_unif, ← hrv]
    exact mul_le_mul h3 h2 (integral_nonneg fun w ↦ transferKer_nonneg _ _) (by positivity)
  · -- the integral in `v` over `ℝ`, and `t = (v - y) / R`
    have h1 : ∫ v in Icc (-(R / 2)) (R / 2), Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ≤
        R * ∫ t : ℝ, Real.log (1 + 1 / t ^ 2) :=
      (setIntegral_le_integral hgi (.of_forall hg0)).trans_eq hgv
    rw [setIntegral_const, Real.volume_real_Icc_of_le H.lt.le, smul_eq_mul]
    calc _ ≤ 2 / ((β - α) * R) * ((β - α) * (R * ∫ t : ℝ, Real.log (1 + 1 / t ^ 2))) := by
          gcongr
      _ = _ := by field_simp

/-! ### The three inequalities (1520-1526) -/

/-- (1518-1526): one solution `u` of `∂̄u = f ∂̄χ_R` for which each inequality of the display holds, with
`Φ = Ψ + b_{N,R}` and `A_R = {R ≤ |z| ≤ 2R}`. The constants `C` of the display are, in this order,
`e^{2c₀}`, `17² e^{2c₀}` and `17² K² e^{2c₀}`, where `c₀ = ∫ log (1 + t⁻²) dt` and `|∇χ_R| ≤ K / R`. -/
theorem IsPlate.exists_solution_display (H : IsPlate R α β E) (hR : 4 * Real.pi ≤ (β - α) * R)
    (hΨ : LocBdd Ψ) (hE : LaplacianGE Ψ (E.indicator fun _ ↦ 2) univ) (hsub : E ⊆ ball 0 R)
    (hχ : IsCutoff χ₀ R K) (hf : Differentiable ℂ f) :
    ∃ u, DbarEq u (fun z ↦ f z * dbar (fun w ↦ (χ₀ w : ℂ)) z) ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area ≤
        ENNReal.ofReal (Real.exp (2 * transferConst)) * ∫⁻ z, ‖u z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(Ψ z + transfer R (unif E) z))) ∂area ∧
      ENNReal.ofReal (Real.exp (2 * transferConst)) * ∫⁻ z, ‖u z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(Ψ z + transfer R (unif E) z))) ∂area ≤
        ENNReal.ofReal (17 ^ 2 * Real.exp (2 * transferConst) * R ^ 2) *
          ∫⁻ z, ‖f z * dbar (fun w ↦ (χ₀ w : ℂ)) z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(Ψ z + transfer R (unif E) z))) ∂area ∧
      ENNReal.ofReal (17 ^ 2 * Real.exp (2 * transferConst) * R ^ 2) *
          ∫⁻ z, ‖f z * dbar (fun w ↦ (χ₀ w : ℂ)) z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(Ψ z + transfer R (unif E) z))) ∂area ≤
        ENNReal.ofReal (17 ^ 2 * K ^ 2 * Real.exp (2 * transferConst)) *
          ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖f z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-Ψ z)) ∂area := by
  have hR0 := H.R_pos
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hχ.deriv 0)
    by_contra hcon
    exact absurd h (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hcon) hR0))
  set A : Set ℂ := {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R} with hA
  have hAc : IsClosed A := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  set h : ℂ → ℂ := fun z ↦ f z * dbar (fun w ↦ (χ₀ w : ℂ)) z with hh
  have hχ' : ContDiff ℝ ∞ fun z ↦ (χ₀ z : ℂ) := contDiff_ofReal hχ.smooth
  have hχc' : HasCompactSupport fun z ↦ (χ₀ z : ℂ) :=
    hχ.compact.comp_left (g := fun x : ℝ ↦ (x : ℂ)) ofReal_zero
  have hhs : ContDiff ℝ ∞ h :=
    ((hf.contDiff (n := ∞)).restrict_scalars ℝ).mul (contDiff_dbar hχ' (by simp))
  have hhc : HasCompactSupport h := (hasCompactSupport_dbar hχc').mul_left
  have hhA : ∀ z, h z ≠ 0 → z ∈ A := fun z hz ↦ by
    by_contra hcon
    have h1 := hχ.enorm_dbar_le z
    rw [indicator_of_notMem hcon] at h1
    exact hz (by simp [hh, eNorm_eq_zero.1 (le_antisymm h1 zero_le)])
  have hhs' : tsupport h ⊆ ball 0 (3 * R) := by
    refine (closure_minimal (fun z hz ↦ hhA z hz) hAc).trans fun z hz ↦ ?_
    rw [mem_ball_zero_iff]; linarith [hz.2]
  obtain ⟨u, hu, hue⟩ := exists_dbarEq_of_laplacianGE (hΨ.add H.locBdd)
    (H.laplacianGE_zero hR hΨ hE) (by positivity) hhs hhc isOpen_ball hhs'
    (H.laplacianGE_ball hR hΨ hE hsub)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    linarith [H.transfer_le z]
  · refine (mul_le_mul' le_rfl hue).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 2
    field_simp
  · have h3 : ∀ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Ψ z + transfer R (unif E) z))) ≤
        A.indicator (fun z ↦ ENNReal.ofReal ((K / R) ^ 2) *
          (‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)))) z := fun z ↦ by
      by_cases hz : z ∈ A
      · have h4 := hχ.enorm_dbar_le z
        rw [indicator_of_mem hz] at h4 ⊢
        calc _ ≤ (‖f z‖ₑ * ENNReal.ofReal (K / R)) ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) := by
              refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
              · rw [hh, eNorm_mul]; gcongr
              · linarith [transfer_nonneg R (unif E) z]
          _ = _ := by rw [mul_pow, ENNReal.ofReal_pow (by positivity)]; ring
      · have h4 : h z = 0 := by by_contra hcon; exact hz (hhA z hcon)
        simp [h4]
    refine (mul_le_mul' le_rfl (lintegral_mono h3)).trans_eq ?_
    rw [lintegral_indicator hAc.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp

/-! ### Finiteness for `h_{N,R}` (1527-1533) -/

/-- "Or equivalently" (1529-1533): the two integrals agree, for every function `g`. -/
theorem lintegral_exp_HN_mul (g : ℂ → ℂ) :
    ∫⁻ z, ‖exp (HN Q N a' s θ' z) * g z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ (chart a' s θ' z)).toReal))) ∂area =
      ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a' s θ' z)) ∂area := by
  refine lintegral_congr fun z ↦ ?_
  rw [exp_neg_PsiN, eNorm_mul, mul_pow, ENNReal.ofReal_mul (by positivity), ← ofReal_norm (exp _),
    ENNReal.ofReal_pow (norm_nonneg _)]
  ring

/-- Weighted integrals of continuous functions over compact sets are finite. -/
theorem setLIntegral_weight_lt_top (hΨ : LocBdd Ψ) (hf : Continuous f) {T : Set ℂ}
    (hT : IsCompact T) :
    ∫⁻ z in T, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area < ⊤ := by
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M, hM⟩ := hΨ.bdd T hT
  have hb : ∀ z ∈ T, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ≤
      ENNReal.ofReal C ^ 2 * ENNReal.ofReal (Real.exp M) := fun z hz ↦ by
    refine mul_le_mul' (pow_le_pow_left ?_ 2) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC z hz)
    · linarith [(abs_le.1 (hM z hz)).1]
  refine (setLIntegral_mono' hT.measurableSet hb).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top) hT.measure_lt_top

theorem isCompact_annulus (R : ℝ) : IsCompact {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R} :=
  (isCompact_closedBall (0 : ℂ) (2 * R)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun _ hz ↦ mem_closedBall_zero_iff.2 hz.2

/-- `χ_R f - u ∈ L²(e^{-Ψ} dA)` if `u` is (1529). -/
theorem IsCutoff.lintegral_sub_lt_top (hχ : IsCutoff χ₀ R K) (hΨ : LocBdd Ψ) (hf : Continuous f)
    (hu : ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area < ⊤) :
    ∫⁻ z, ‖χ₀ z * f z - u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area < ⊤ := by
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-Ψ z)) with hw
  have hwm : Measurable w := measurable_exp_neg hΨ
  have hc : Continuous fun z ↦ (χ₀ z : ℂ) * f z :=
    (continuous_ofReal.comp hχ.smooth.continuous).mul hf
  have h1 : ∫⁻ z, ‖(χ₀ z : ℂ) * f z‖ₑ ^ 2 * w z ∂area < ⊤ := by
    have h1 := setLIntegral_weight_lt_top hΨ hc (isCompact_closedBall (0 : ℂ) (2 * R))
    rwa [setLIntegral_eq_of_support_subset] at h1
    refine fun z hz ↦ ball_subset_closedBall (hχ.supp (subset_tsupport _ fun h0 ↦ hz ?_))
    simp [h0]
  calc ∫⁻ z, ‖χ₀ z * f z - u z‖ₑ ^ 2 * w z ∂area
      ≤ ∫⁻ z, (2 * (‖(χ₀ z : ℂ) * f z‖ₑ ^ 2 * w z) + 2 * (‖u z‖ₑ ^ 2 * w z)) ∂area := by
        refine lintegral_mono fun z ↦ ?_
        rw [← mul_add, ← add_mul, ← mul_assoc]
        refine mul_le_mul' ?_ le_rfl
        exact (pow_le_pow_left (eNorm_sub_le (a := (χ₀ z : ℂ) * f z) (b := u z)) 2).trans
          (enorm_add_sq_le _ _)
    _ = 2 * ∫⁻ z, ‖(χ₀ z : ℂ) * f z‖ₑ ^ 2 * w z ∂area + 2 * ∫⁻ z, ‖u z‖ₑ ^ 2 * w z ∂area := by
        rw [lintegral_add_left (by have := hc.measurable; fun_prop),
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) h1, ENNReal.mul_lt_top (by simp) hu⟩

/-! ### The displays in the setting of `lem:approx` -/

/-- The display (1497-1502) for `E_{N,R}` (1475-1477), along `n j → ∞`: `J = [α, β]` is a closed
interval in the interior of `S`, `ℓ = β - α`, and `R` is large. -/
theorem transfer_display_along {n : ℕ → ℕ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hαβ : α < β) (hJ : Icc α β ⊆ interior S) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j : ℕ in atTop, ∀ z : ℂ,
      0 ≤ transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
        α β R)) z ∧
      transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) α β R)) z ≤
        2 / ((β - α) * R) * ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2),
          Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ∧
      2 / ((β - α) * R) * ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2),
          Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ≤ 2 * ∫ t : ℝ, Real.log (1 + 1 / t ^ 2) ∧
      Integrable fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2) := by
  obtain ⟨U, H⟩ := exists_seqData hset (densityNear_of_setting hset hp hc) hc hn ha θ hS harea
  refine ⟨2 * (|α| + |β|) + 1, by positivity, fun R hR ↦ ?_⟩
  filter_upwards [eventually_plate hset H hαβ (hJ.trans interior_subset) (by linarith)] with j hj z
  exact hj.1.transfer_display inter_subset_right z

/-- The displays (1521-1526) and (1530-1533) in the setting of `lem:approx`, along `n j → ∞`, with
`f = transform S b ∈ 𝒟`, `Ψ_N = PsiN …`, `Φ = Ψ_N + b_{N,R}` and `E_{N,R} = plate …`. For fixed large `R`
and all large `j`, there is one `u = u_{N,R}` with `∂̄u = f ∂̄χ_R` and all three inequalities, the last
integral is finite, and `h = h_{N,R}` is the entire representative of `χ_R f - u`, with finite weighted
norm in both printed forms. -/
theorem solution_display_along {n : ℕ → ℕ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {χ : ℝ → ℂ → ℝ} {Cχ : ℝ} (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R)
    (hαβ : α < β) (hJ : Icc α β ⊆ interior S) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j : ℕ in atTop, ∀ b : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S → ∃ u h : ℂ → ℂ,
        DbarEq u (fun z ↦ transform S b z * dbar (fun w ↦ (χ R w : ℂ)) z) ∧
        ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
            (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area ≤
          ENNReal.ofReal (Real.exp (2 * transferConst)) * ∫⁻ z, ‖u z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
              transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                α β R)) z))) ∂area ∧
        ENNReal.ofReal (Real.exp (2 * transferConst)) * ∫⁻ z, ‖u z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
              transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                α β R)) z))) ∂area ≤
          ENNReal.ofReal (17 ^ 2 * Real.exp (2 * transferConst) * R ^ 2) *
            ∫⁻ z, ‖transform S b z * dbar (fun w ↦ (χ R w : ℂ)) z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
              (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
                transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                  α β R)) z))) ∂area ∧
        ENNReal.ofReal (17 ^ 2 * Real.exp (2 * transferConst) * R ^ 2) *
            ∫⁻ z, ‖transform S b z * dbar (fun w ↦ (χ R w : ℂ)) z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
              (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
                transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                  α β R)) z))) ∂area ≤
          ENNReal.ofReal (17 ^ 2 * Cχ ^ 2 * Real.exp (2 * transferConst)) *
            ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal
              (Real.exp (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area ∧
        ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal
            (Real.exp (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area < ⊤ ∧
        Differentiable ℂ h ∧ (∀ᵐ z ∂area, χ R z * transform S b z - u z = h z) ∧
        ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
          (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area < ⊤ ∧
        ∫⁻ z, ‖exp (HN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z) * h z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(n j * (hatQ Q σ
            (chart (a j) (scale (fieldLap Q p) (n j)) (θ j) z)).toReal))) ∂area < ⊤ := by
  obtain ⟨U, H⟩ := exists_seqData hset (densityNear_of_setting hset hp hc) hc hn ha θ hS harea
  have hl := sub_pos.2 hαβ
  refine ⟨max (2 * (|α| + |β|) + 1) (4 * Real.pi / (β - α)), lt_max_of_lt_left (by positivity),
    fun R hR ↦ ?_⟩
  have hR1 : 2 * (|α| + |β|) < R := by linarith [(le_max_left _ _).trans hR]
  have hR2 : 4 * Real.pi ≤ (β - α) * R := by
    have := (div_le_iff₀ hl).1 ((le_max_right _ _).trans hR); linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := hχ R (lt_of_le_of_lt (by positivity) hR1)
  have hcut : IsCutoff (χ R) R Cχ := ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [eventually_plate hset H hαβ (hJ.trans interior_subset) hR1] with j hj b hb hbc hbs
  have hfd : Differentiable ℂ (transform S b) :=
    Fourier.differentiable_transform hb.continuous.measurable (Fourier.gaussSq_lt_top hS
      (Fourier.bnormSq_lt_top_of_compactSupport hS.closed.measurableSet 1 hb.continuous hbc hbs))
  have hΨ := locBdd_PsiN hset (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
  obtain ⟨u, hu, c1, c2, c3⟩ := hj.1.exists_solution_display hR2 hΨ hj.2
    (inter_subset_right.trans (rect_subset_ball hR1)) hcut hfd
  have hfin := setLIntegral_weight_lt_top hΨ hfd.continuous (isCompact_annulus R)
  have hufin := (c1.trans (c2.trans c3)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  obtain ⟨h, hh, hae⟩ := exists_entire_of_dbarEq (dbarEq_cutoff_sub hfd hcut.smooth hcut.compact hu)
  have hae' : ∀ᵐ z ∂area, (χ R z : ℂ) * transform S b z - u z = h z := Potential.ae_area_iff.2 hae
  have hhfin := hcut.lintegral_sub_lt_top hΨ hfd.continuous hufin
  rw [lintegral_congr_ae (hae'.mono fun z hz ↦ by rw [hz])] at hhfin
  exact ⟨u, h, hu, c1, c2, c3, hfin, hh, hae', hhfin, by rwa [lintegral_exp_HN_mul]⟩

end AKMW.Dbar

end
