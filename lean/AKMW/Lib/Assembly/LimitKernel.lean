module

public import AKMW.Lib.Fourier.Reproducing
public import AKMW.Lib.Fourier.Core

/-!
# The diagonal of `L_λ` as an extremal value

`L_λ(z, z)` is the largest value of `|f(z)|²` on the unit ball of `ℋ_λ` (paper 1363-1366), and it is
the supremum over the core `𝒟` (paper 1581-1585). The kernel `L_λ(z, v̄)` is entire on `ℂ²`.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ → ℂ}

/-- The functions `b` in the core `𝒟 = {B b : b ∈ C_c^∞(2I°)}` (1338-1340). -/
@[expose] def IsCore (S : Set ℝ) (b : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ freq S

theorem IsCore.measurable (h : IsCore S b) : Measurable b := h.1.continuous.measurable

theorem IsCore.bnormSq_lt_top (hS : IsStripInterval S) (lam : ℝ≥0∞) (h : IsCore S b) :
    bnormSq S lam b < ⊤ :=
  bnormSq_lt_top_of_compactSupport hS.measurableSet lam h.1.continuous h.2.1 h.2.2

theorem lintegral_freqMeasure_sq (hS : MeasurableSet S) (lam : ℝ≥0∞) (hb : Measurable b) :
    ∫⁻ t, ‖b t‖ₑ ^ 2 ∂freqMeasure S lam = bnormSq S lam b := by
  rw [← eLpNorm_freqMeasure_sq hS lam hb, eLpNorm_two_sq hb.aestronglyMeasurable]

theorem transform_eq_integral (hS : IsStripInterval S) (lam : ℝ≥0∞) (b : ℝ → ℂ) (w : ℂ) :
    transform S b w = ∫ t, b t * conj (kvec S lam w t) ∂freqMeasure S lam := by
  rw [integral_freqMeasure hS, integral_mul_conj_kvec hS]

/-- `L_λ(w, w) = ‖k_w‖²`, a nonnegative real number. -/
theorem Lker_self (hS : IsStripInterval S) (lam : ℝ≥0∞) (w : ℂ) :
    Lker S lam w w = ((Lker S lam w w).re : ℂ) ∧ 0 ≤ (Lker S lam w w).re ∧
      ENNReal.ofReal (Lker S lam w w).re = bnormSq S lam (kvec S lam w) := by
  have hm := measurable_kvec hS.measurableSet lam w
  have h1 : Lker S lam w w = ((∫ t, ‖kvec S lam w t‖ ^ 2 ∂freqMeasure S lam : ℝ) : ℂ) := by
    rw [Lker_eq_transform, transform_eq_integral hS lam, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [mul_conj, normSq_eq_norm_sq]
  have h2 : (Lker S lam w w).re = ∫ t, ‖kvec S lam w t‖ ^ 2 ∂freqMeasure S lam := by
    rw [h1, ofReal_re]
  have h3 : MemLp (kvec S lam w) 2 (freqMeasure S lam) :=
    (memLp_freqMeasure_iff hS.measurableSet hm).2 (bnormSq_kvec_lt_top hS lam w)
  refine ⟨by rw [h2]; exact h1, by rw [h2]; positivity, ?_⟩
  rw [h2, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 h3)
    (ae_of_all _ fun _ ↦ by positivity), ← lintegral_freqMeasure_sq hS.measurableSet lam hm]
  refine lintegral_congr fun t ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `|f(w)|² ≤ L_λ(w, w) ‖f‖²` for `f ∈ ℋ_λ` (1363-1366). -/
theorem enorm_transform_sq_le_diag (hS : IsStripInterval S) (lam : ℝ≥0∞) (hb : Measurable b)
    (w : ℂ) : ‖transform S b w‖ₑ ^ 2 ≤
      ENNReal.ofReal (Lker S lam w w).re * bnormSq S lam b := by
  have hm := measurable_kvec hS.measurableSet lam w
  rw [(Lker_self hS lam w).2.2, transform_eq_integral hS lam,
    ← lintegral_freqMeasure_sq hS.measurableSet lam hb,
    ← lintegral_freqMeasure_sq hS.measurableSet lam hm, mul_comm]
  refine le_trans ?_ (lintegral_mul_sq_le _ (by fun_prop) (by fun_prop))
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
  rw [eNorm_mul, RCLike.eNorm_conj]

theorem transform_sub (hS : IsStripInterval S) {k : ℝ → ℂ} (hb : Measurable b) (hk : Measurable k)
    (hb' : bnormSq S lam b < ⊤) (hk' : bnormSq S lam k < ⊤) (z : ℂ) :
    transform S (b - k) z = transform S b z - transform S k z := by
  rw [transform, transform, transform, ← mul_sub,
    ← integral_sub (integrableOn_exp_mul hb (gaussSq_lt_top hS hb') z)
      (integrableOn_exp_mul hk (gaussSq_lt_top hS hk') z)]
  simp only [Pi.sub_apply, mul_sub]

/-- If `|f(z)|² ≤ M ‖f‖²` on the core `𝒟`, then `L_λ(z, z) ≤ M`: the density argument of
(1581-1585). -/
theorem diag_le_of_core (hS : IsStripInterval S) (lam : ℝ≥0∞) (z : ℂ) {M : ℝ≥0∞}
    (h : ∀ b, IsCore S b → ‖transform S b z‖ₑ ^ 2 ≤ M * bnormSq S lam b) :
    ENNReal.ofReal (Lker S lam z z).re ≤ M := by
  by_cases hMt : M = ⊤
  · rw [hMt]; exact le_top
  have hSm := hS.measurableSet
  set k := kvec S lam z with hk
  have hkm : Measurable k := measurable_kvec hSm lam z
  have hkt : bnormSq S lam k < ⊤ := bnormSq_kvec_lt_top hS lam z
  set μ := freqMeasure S lam
  have hN (b : ℝ → ℂ) (hb : Measurable b) : eLpNorm b 2 μ ^ 2 = bnormSq S lam b :=
    eLpNorm_freqMeasure_sq hSm lam hb
  set K := eLpNorm k 2 μ with hK
  have hLK : ENNReal.ofReal (Lker S lam z z).re = K ^ 2 := by
    rw [(Lker_self hS lam z).2.2, ← hN k hkm]
  have hKt : K ≠ ⊤ := by
    intro h1
    have := hN k hkm
    rw [← hK, h1] at this
    rw [← this] at hkt
    simp at hkt
  set M' := M ^ (1 / 2 : ℝ) with hM'
  have hM2 : M' ^ 2 = M := by
    rw [hM', ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hM't : M' ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hMt
  -- the inequality with an error `δ`
  have key : ∀ δ : ℝ≥0∞, 0 < δ → K ^ 2 ≤ M' * (K + δ) + K * δ := by
    intro δ hδ
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_smooth_approx hS lam hkm hkt (ε := δ ^ 2) (by positivity)
    have hbc : IsCore S b := ⟨hb1, hb2, hb3⟩
    have hbm := hbc.measurable
    have h1 : eLpNorm (k - b) 2 μ ≤ δ := by
      rw [← hN _ (hkm.sub hbm)] at hb4
      exact ((ENNReal.pow_lt_pow_left_iff two_ne_zero).1 hb4).le
    have h2 : eLpNorm b 2 μ ≤ K + δ := by
      have h3 : b = k - (k - b) := by simp
      calc eLpNorm b 2 μ = eLpNorm (k - (k - b)) 2 μ := by rw [← h3]
        _ ≤ eLpNorm k 2 μ + eLpNorm (k - b) 2 μ := eLpNorm_sub_le one_le_two
        _ ≤ _ := by gcongr
    have h4 : ‖transform S b z‖ₑ ≤ M' * eLpNorm b 2 μ := by
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [mul_pow, hM2, hN b hbm]
      exact h b hbc
    have h5 : ‖transform S (k - b) z‖ₑ ≤ K * eLpNorm (k - b) 2 μ := by
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [mul_pow, hN _ (hkm.sub hbm), ← hLK]
      exact enorm_transform_sq_le_diag hS lam (hkm.sub hbm) z
    have h6 : ‖transform S k z‖ₑ = K ^ 2 := by
      rw [← hLK, hk, ← Lker_eq_transform, (Lker_self hS lam z).1, ← ofReal_norm, norm_real,
        Real.norm_of_nonneg (Lker_self hS lam z).2.1, ofReal_re]
    have h7 : transform S k z = transform S b z + transform S (k - b) z := by
      rw [transform_sub hS hkm hbm hkt (hbc.bnormSq_lt_top hS lam)]; ring
    calc K ^ 2 = ‖transform S b z + transform S (k - b) z‖ₑ := by rw [← h7, h6]
      _ ≤ ‖transform S b z‖ₑ + ‖transform S (k - b) z‖ₑ := eNorm_add_le _ _
      _ ≤ M' * (K + δ) + K * δ := add_le_add (h4.trans (by gcongr)) (h5.trans (by gcongr))
  have hlim : Tendsto (fun δ : ℝ≥0∞ ↦ M' * (K + δ) + K * δ) (𝓝[>] 0) (𝓝 (M' * (K + 0) + K * 0)) := by
    have h0 : Tendsto (fun δ : ℝ≥0∞ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (.inr hM't)).add
      (ENNReal.Tendsto.const_mul h0 (.inr hKt))
  have h8 : K ^ 2 ≤ M' * K := by
    have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ ↦ key δ hδ)
    simpa using this
  rw [hLK]
  by_cases hK0 : K = 0
  · rw [hK0]; simp
  have h9 : K ≤ M' := by
    rw [sq] at h8
    exact (ENNReal.mul_le_mul_iff_left hK0 hKt).1 h8
  calc K ^ 2 ≤ M' ^ 2 := by gcongr
    _ = M := hM2

/-- `sup_{f ∈ 𝒟} |f(z)|² / ‖f‖² = L_λ(z, z)` (1581-1585). In `[0, ∞]` one has `0 / 0 = 0`, so the
function `f = 0` does not have to be excluded. -/
theorem iSup_core_eq (hS : IsStripInterval S) (lam : ℝ≥0∞) (z : ℂ) :
    ⨆ (b : ℝ → ℂ) (_ : IsCore S b), ‖transform S b z‖ₑ ^ 2 /
      ∫⁻ v, ‖transform S b v‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam v) ∂area =
        ENNReal.ofReal (Lker S lam z z).re := by
  have h1 (b : ℝ → ℂ) (hb : IsCore S b) :
      ∫⁻ v, ‖transform S b v‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam v) ∂area = bnormSq S lam b :=
    lintegral_transform hS.measurableSet lam hb.measurable
      (gaussSq_lt_top hS (hb.bnormSq_lt_top hS lam))
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (diag_le_of_core hS lam z fun b hb ↦ ?_)
  · rw [h1 b hb]
    exact ENNReal.div_le_of_le_mul (enorm_transform_sq_le_diag hS lam hb.measurable z)
  · have h2 := enorm_transform_sq_le_diag hS lam hb.measurable z
    by_cases h0 : bnormSq S lam b = 0
    · rw [h0, mul_zero] at h2 ⊢; exact h2
    · rw [← ENNReal.div_le_iff h0 (hb.bnormSq_lt_top hS lam).ne, ← h1 b hb]
      exact le_iSup₂ (f := fun (b : ℝ → ℂ) (_ : IsCore S b) ↦ ‖transform S b z‖ₑ ^ 2 /
        ∫⁻ v, ‖transform S b v‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam v) ∂area) b hb

/-- `L_λ(z, v̄)` is entire on `ℂ²`. -/
theorem differentiable_Lker (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    Differentiable ℂ fun x : ℂ × ℂ ↦ Lker S lam x.1 (conj x.2) := by
  have hE := differentiable_integral_exp_mul (measurable_kvec hS.measurableSet lam 0)
    (gaussSq_lt_top hS (bnormSq_kvec_lt_top hS lam 0))
  have h0 : (Real.sqrt (Real.pi / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 (x : ℂ × ℂ) : Lker S lam x.1 (conj x.2) = exp (-(x.1 ^ 2 + x.2 ^ 2) / 2) / 2 *
      ((Real.sqrt (Real.pi / 2) : ℂ)⁻¹ *
        ∫ t in freq S, exp (t * (x.1 + x.2)) * kvec S lam 0 t) := by
    rw [Lker, conj_conj, ← integral_const_mul (Real.sqrt (Real.pi / 2) : ℂ)⁻¹]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [kvec, map_zero, mul_zero, exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div]
    field_simp
  simp_rw [h1]
  have h2 : Differentiable ℂ fun x : ℂ × ℂ ↦
      ∫ t in freq S, exp (t * (x.1 + x.2)) * kvec S lam 0 t :=
    Differentiable.comp (𝕜 := ℂ) (g := fun z : ℂ ↦ ∫ t in freq S, exp (t * z) * kvec S lam 0 t)
      (f := fun x : ℂ × ℂ ↦ x.1 + x.2) hE (differentiable_fst.add differentiable_snd)
  fun_prop

end AKMW.Assembly

end
