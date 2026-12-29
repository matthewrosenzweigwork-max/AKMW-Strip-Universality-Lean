module

public import AKMW.Lib.Dbar.Hormander
public import AKMW.Lib.Dbar.Plate
public import AKMW.Lib.Dbar.PrintedAdjoint
public import TauCeti.Analysis.Normed.Module.WeakDual.SeqCompact
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak limits in the spaces `L²(e^{-Φ_k} dA)` (1426-1429)

"By a diagonal extraction, we obtain a weak limit in each of the spaces `L²(e^{-Φ_k} dA)`. These limits
all agree as distributions and solve the desired equation." One subsequence is extracted for `k = 0`;
for every other `k`, each further weak limit agrees with the first one as a distribution, so the same
subsequence converges weakly in every space.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

public section

namespace AKMW.Dbar

variable {P P₁ P₂ : ℂ → ℝ} {f g : ℂ → ℂ} {B : ℝ≥0∞}

theorem eLpNorm_two_sq (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

theorem memLp_two_of_lintegral_le (hf : AEStronglyMeasurable f volume) (hB : B ≠ ⊤)
    (h : ∫⁻ z, ‖f z‖ₑ ^ 2 ≤ B) : MemLp f 2 volume := by
  have h1 : eLpNorm f 2 volume ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hf]; exact h.trans_lt hB.lt_top
  have h2 : eLpNorm f 2 volume < ⊤ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at h1
    simp at h1
  exact (memLp_two_iff_integrable_sq_norm hf).2 ⟨(hf.norm.pow 2), by
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) (h.trans_lt hB.lt_top)
    refine lintegral_congr fun z ↦ ?_
    rw [enorm_pow, enorm_norm]⟩

/-- Bounded sequences in `L²(ℂ)` have weakly convergent subsequences. -/
theorem exists_weak_subseq {f : ℕ → ℂ → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) (hB : B ≠ ⊤)
    (hb : ∀ i, ∫⁻ z, ‖f i z‖ₑ ^ 2 ≤ B) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ v : ℂ → ℂ, StronglyMeasurable v ∧ MemLp v 2 volume ∧
      ∫⁻ z, ‖v z‖ₑ ^ 2 ≤ B ∧ ∀ g : ℂ → ℂ, MemLp g 2 volume →
        Tendsto (fun i ↦ ∫ z, g z * conj (f (m i) z)) atTop (𝓝 (∫ z, g z * conj (v z))) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  set H := Lp ℂ 2 (volume : Measure ℂ) with hH
  set x : ℕ → H := fun i ↦ (hf i).toLp (f i) with hx
  have e : ∀ {f : ℂ → ℂ} (hf : MemLp f 2 volume), ‖hf.toLp f‖ₑ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 :=
    fun {f} hf ↦ by rw [Lp.enorm_toLp, eLpNorm_two_sq hf.aestronglyMeasurable]
  have hbx : ∀ i, ‖InnerProductSpace.toDual ℂ H (x i)‖ ≤ Real.sqrt B.toReal := fun i ↦ by
    rw [LinearIsometryEquiv.norm_map]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖x i‖ₑ ^ 2 ≤ B := (e (hf i)).trans_le (hb i)
    have h2 := ENNReal.toReal_mono hB h1
    rwa [ENNReal.toReal_pow, toReal_enorm] at h2
  obtain ⟨m, hm, W, hW, hlim⟩ := TauCeti.exists_strictMono_tendsto_apply_of_isSeparable hbx
    (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set H))
  set y : H := (InnerProductSpace.toDual ℂ H).symm W with hy
  refine ⟨m, hm, y, Lp.stronglyMeasurable y, Lp.memLp y, ?_, fun g hg ↦ ?_⟩
  · have h1 : ‖y‖ ≤ Real.sqrt B.toReal := by rw [hy, LinearIsometryEquiv.norm_map]; exact hW
    have h2 : ‖y‖ ^ 2 ≤ B.toReal := by
      have := pow_le_pow_left₀ (norm_nonneg y) h1 2
      rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at this
    have h3 := e (Lp.memLp y)
    rw [Lp.toLp_coeFn] at h3
    rw [← h3, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal hB]
    exact ENNReal.ofReal_le_ofReal h2
  · have h1 := hlim (hg.toLp g) (Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_univ _)))
    have h2 : W (hg.toLp g) = ⟪y, hg.toLp g⟫_ℂ := by
      rw [hy, InnerProductSpace.toDual_symm_apply]
    have h3 := inner_toLp hg (Lp.memLp y)
    rw [Lp.toLp_coeFn] at h3
    rw [h2, h3] at h1
    refine h1.congr fun i ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply]
    exact inner_toLp hg (hf (m i))

theorem hw_mul_hw (P₁ P₂ : ℂ → ℝ) (z : ℂ) :
    hw P₁ z * hw P₂ z = hw (fun z ↦ P₁ z + P₂ z) z := by
  simp only [hw]
  rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring

theorem conj_hw (P : ℂ → ℝ) (z : ℂ) : conj (hw P z) = hw P z := conj_ofReal _

theorem enorm_hw_mul_sq (P : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖hw P z * f z‖ₑ ^ 2 = ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (P z)) := by
  rw [enorm_mul, mul_pow, ← ofReal_norm (hw P z), ← ENNReal.ofReal_pow (norm_nonneg _), norm_hw_sq,
    mul_comm]

/-- Multiplication by `e^{P/2}` with `P` locally bounded preserves local integrability. -/
theorem locallyIntegrable_hw_mul (h : LocBdd P) (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun z ↦ hw P z * f z) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  obtain ⟨C, hC⟩ := h.bdd K hK
  refine Integrable.mono' ((hf K hK).norm.const_mul (Real.exp (C / 2)))
    ((measurable_hw h).aestronglyMeasurable.mul (hf K hK).aestronglyMeasurable)
    ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun z hz ↦ ?_))
  rw [norm_mul, norm_hw]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  linarith [le_abs_self (P z), hC z hz]

/-- (1426-1429), extraction. If the `u_j` are bounded in every space `L²(e^{-Φ_k})`, uniformly in `k`
and in `j ≥ J_k`, then one subsequence converges weakly in all these spaces to the same function. -/
theorem exists_weak_limit {Φs : ℕ → ℂ → ℝ} (hΦ : ∀ k, LocBdd (Φs k)) {u : ℕ → ℂ → ℂ}
    (hu : ∀ j, AEStronglyMeasurable (u j) volume) (hB : B ≠ ⊤) {J : ℕ → ℕ}
    (hb : ∀ k, ∀ j ≥ J k, ∫⁻ z, ‖u j z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φs k z)) ≤ B) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ v : ℂ → ℂ, StronglyMeasurable v ∧
      LocallyIntegrable v volume ∧
      (∀ k, ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φs k z)) ≤ B) ∧
      ∀ k, ∀ g : ℂ → ℂ, MemLp (fun z ↦ hw (fun z ↦ -Φs k z) z * g z) 2 volume →
        Tendsto (fun i ↦ ∫ z, u (m i) z * conj (g z) * (Real.exp (-Φs k z) : ℂ)) atTop
          (𝓝 (∫ z, v z * conj (g z) * (Real.exp (-Φs k z) : ℂ))) := by
  set w : ℕ → ℂ → ℂ := fun k ↦ hw fun z ↦ -Φs k z with hw'
  have hwm : ∀ k, Measurable (w k) := fun k ↦ measurable_hw (hΦ k).neg
  have hbw : ∀ k, ∀ j ≥ J k, ∫⁻ z, ‖w k z * u j z‖ₑ ^ 2 ≤ B := fun k j hj ↦ by
    simp only [hw', enorm_hw_mul_sq]; exact hb k j hj
  have hmem : ∀ k, ∀ j ≥ J k, MemLp (fun z ↦ w k z * u j z) 2 volume := fun k j hj ↦
    memLp_two_of_lintegral_le ((hwm k).aestronglyMeasurable.mul (hu j)) hB (hbw k j hj)
  -- the extraction for `k = 0`
  obtain ⟨m₀, hm₀, v₀, hv₀m, hv₀, -, hlim₀⟩ := exists_weak_subseq
    (f := fun i z ↦ w 0 z * u (i + J 0) z) (fun i ↦ hmem 0 _ (Nat.le_add_left _ _)) hB
    fun i ↦ hbw 0 _ (Nat.le_add_left _ _)
  set m : ℕ → ℕ := fun i ↦ m₀ i + J 0 with hm
  have hmm : StrictMono m := fun i j hij ↦ Nat.add_lt_add_right (hm₀ hij) _
  set v : ℂ → ℂ := fun z ↦ hw (Φs 0) z * v₀ z with hv
  have hvm : StronglyMeasurable v :=
    (measurable_hw (hΦ 0)).stronglyMeasurable.mul hv₀m
  have hvl : LocallyIntegrable v volume :=
    locallyIntegrable_hw_mul (hΦ 0) (hv₀.locallyIntegrable one_le_two)
  -- the limits agree as distributions
  have key : ∀ k, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → (∀ i, J k ≤ m (n i)) →
      ∃ l : ℕ → ℕ, MemLp (fun z ↦ w k z * v z) 2 volume ∧ ∫⁻ z, ‖w k z * v z‖ₑ ^ 2 ≤ B ∧
        ∀ g : ℂ → ℂ, MemLp g 2 volume → Tendsto (fun i ↦ ∫ z, g z * conj (w k z * u (m (n (l i))) z))
          atTop (𝓝 (∫ z, g z * conj (w k z * v z))) := by
    intro k n hn hJ
    obtain ⟨l, hl, y, -, hy, hyB, hlim⟩ := exists_weak_subseq
      (f := fun i z ↦ w k z * u (m (n i)) z) (fun i ↦ hmem k _ (hJ i)) hB fun i ↦ hbw k _ (hJ i)
    have hae : ∀ᵐ z, conj (y z) = conj (w k z * v z) := by
      have hc : ∀ {f : ℂ → ℂ}, LocallyIntegrable f volume →
          LocallyIntegrable (fun z ↦ conj (f z)) volume := fun {f} hf ↦ by
        rw [locallyIntegrable_iff] at hf ⊢
        exact fun K hK ↦ (hf K hK).norm.mono'
          (continuous_conj.comp_aestronglyMeasurable (hf K hK).aestronglyMeasurable)
          (.of_forall fun z ↦ by rw [RCLike.norm_conj])
      refine ae_eq_of_integral_contDiff_smul_eq (hc (hy.locallyIntegrable one_le_two))
        (hc (locallyIntegrable_hw_mul (hΦ k).neg hvl)) fun φ hφ hφc ↦ ?_
      have hφ' : Continuous fun z ↦ (φ z : ℂ) := continuous_ofReal.comp hφ.continuous
      have hφc' : HasCompactSupport fun z ↦ (φ z : ℂ) :=
        hφc.comp_left (g := fun x : ℝ ↦ (x : ℂ)) (by simp)
      have hd : LocBdd fun z ↦ Φs 0 z + -Φs k z := (hΦ 0).add (hΦ k).neg
      have h1 := hlim _ (hφ'.memLp_of_hasCompactSupport hφc')
      have h2 := (hlim₀ _ (memLp_hw_mul hd hφ' hφc')).comp (hn.comp hl.tendsto_atTop)
      have h3 : ∀ z, ∀ x : ℂ, hw (fun z ↦ Φs 0 z + -Φs k z) z * x = hw (Φs 0) z * (w k z * x) :=
        fun z x ↦ by rw [← hw_mul_hw, mul_assoc]
      have h4 : ∀ z, hw (Φs 0) z * w 0 z = 1 := fun z ↦ by
        rw [hw', hw_mul_hw]; simp [hw]
      have h5 : ∀ j z, hw (fun z ↦ Φs 0 z + -Φs k z) z * (φ z : ℂ) * conj (w 0 z * u j z) =
          φ z * conj (w k z * u j z) := fun j z ↦ by
        rw [h3, map_mul, map_mul, hw', conj_hw, conj_hw]
        calc _ = (hw (Φs 0) z * w 0 z) * (φ z * (w k z * conj (u j z))) := by rw [hw']; ring
          _ = _ := by rw [h4, one_mul]
      have h6 : ∀ z, hw (fun z ↦ Φs 0 z + -Φs k z) z * (φ z : ℂ) * conj (v₀ z) =
          φ z * conj (w k z * v z) := fun z ↦ by
        rw [h3, map_mul, hv, map_mul, hw', conj_hw, conj_hw]; ring
      have h7 := tendsto_nhds_unique (h2.congr fun i ↦ by
        simp only [Function.comp_apply]
        exact integral_congr_ae (.of_forall fun z ↦ h5 _ z)) h1
      simp only [h6] at h7
      simp only [real_smul]
      exact h7.symm
    have hae' : ∀ᵐ z, y z = w k z * v z := hae.mono fun z hz ↦ star_injective hz
    refine ⟨l, hy.ae_eq hae', ?_, fun g hg ↦ ?_⟩
    · have h9 : ∫⁻ z, ‖w k z * v z‖ₑ ^ 2 = ∫⁻ z, ‖y z‖ₑ ^ 2 :=
        lintegral_congr_ae (hae'.mono fun z hz ↦ by simp only [hz])
      rw [h9]; exact hyB
    · have h8 := hlim g hg
      rwa [integral_congr_ae (g := fun z ↦ g z * conj (w k z * v z))
        (hae'.mono fun z hz ↦ by simp only [hz])] at h8
  refine ⟨m, hmm, v, hvm, hvl, fun k ↦ ?_, fun k g hg ↦ ?_⟩
  · obtain ⟨-, -, h1, -⟩ := key k (fun i ↦ i + J k) (tendsto_add_atTop_nat _) fun i ↦
      (Nat.le_add_left _ _).trans (hmm.le_apply (x := i + J k))
    simpa only [hw', enorm_hw_mul_sq] using h1
  · have h1 : Tendsto (fun i ↦ ∫ z, w k z * g z * conj (w k z * u (m i) z)) atTop
        (𝓝 (∫ z, w k z * g z * conj (w k z * v z))) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((hmm.tendsto_atTop.comp hns).eventually_ge_atTop (J k))
      obtain ⟨l, -, -, hl⟩ := key k (fun i ↦ ns (i + N)) (hns.comp (tendsto_add_atTop_nat N))
        fun i ↦ hN _ (Nat.le_add_left _ _)
      exact ⟨fun i ↦ l i + N, hl _ hg⟩
    have h2 : ∀ f : ℂ → ℂ, conj (∫ z, w k z * g z * conj (w k z * f z)) =
        ∫ z, f z * conj (g z) * (Real.exp (-Φs k z) : ℂ) := fun f ↦ by
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have h3 : w k z * w k z = (Real.exp (-Φs k z) : ℂ) := by
        rw [hw', hw_mul_hw, hw]; congr 2; ring
      simp only [map_mul, conj_conj]
      rw [← h3, show conj (w k z) = w k z from conj_hw _ z]; ring
    have h3 := (continuous_conj.tendsto _).comp h1
    simp only [Function.comp_def, h2] at h3
    exact h3

/-- The weak limit solves the equation (1427-1428). -/
theorem dbarEq_of_weak_limit (hP : LocBdd P) {u : ℕ → ℂ → ℂ} {v h : ℂ → ℂ}
    (hv : LocallyIntegrable v volume)
    (hlim : ∀ g : ℂ → ℂ, MemLp (fun z ↦ hw (fun z ↦ -P z) z * g z) 2 volume →
      Tendsto (fun i ↦ ∫ z, u i z * conj (g z) * (Real.exp (-P z) : ℂ)) atTop
        (𝓝 (∫ z, v z * conj (g z) * (Real.exp (-P z) : ℂ))))
    (hu : ∀ᶠ i in atTop, DbarEq (u i) h) : DbarEq v h := by
  refine ⟨locallyIntegrable_area_iff.2 hv, fun φ hφ hφc ↦ ?_⟩
  have hd : Continuous (dbar φ) :=
    (contDiff_dbar (m := 1) (n := 2) (hφ.of_le (by simp)) (by norm_num)).continuous
  have hdc : HasCompactSupport (dbar φ) := hasCompactSupport_dbar hφc
  have h1 := hlim (fun z ↦ (Real.exp (P z) : ℂ) * conj (dbar φ z)) (by
    refine (memLp_hw_mul hP (continuous_conj.comp hd)
      (hdc.comp_left (g := fun x : ℂ ↦ conj x) (by simp))).ae_eq (.of_forall fun z ↦ ?_)
    simp only [hw, Function.comp_apply]
    rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add]; congr 3; ring)
  have h2 : ∀ f : ℂ → ℂ, ∀ z, f z * conj ((Real.exp (P z) : ℂ) * conj (dbar φ z)) *
      (Real.exp (-P z) : ℂ) = f z * dbar φ z := fun f z ↦ by
    have h3 : (Real.exp (P z) : ℂ) * (Real.exp (-P z) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    rw [map_mul, conj_conj, conj_ofReal]
    linear_combination f z * dbar φ z * h3
  simp only [h2] at h1
  have h4 : ∀ᶠ i in atTop, -(((Real.pi⁻¹ : ℝ) : ℂ) * ∫ z, u i z * dbar φ z) =
      ∫ z, h z * φ z ∂area := hu.mono fun i hi ↦ by
    rw [← integral_area_complex]; exact hi.2 φ hφ hφc
  rw [integral_area_complex]
  exact tendsto_nhds_unique (((h1.const_mul _).neg).congr' h4) tendsto_const_nhds

/-- "Weak lower semicontinuity followed by monotone convergence as `k → ∞`" (1428-1429): the second
step. -/
theorem lintegral_le_of_antitone {Φ : ℂ → ℝ} {Φs : ℕ → ℂ → ℝ} {v : ℂ → ℂ} (hΦ : ∀ k, Measurable (Φs k))
    (hanti : ∀ z, Antitone fun k ↦ Φs k z) (hlim : ∀ z, Tendsto (fun k ↦ Φs k z) atTop (𝓝 (Φ z)))
    (hv : StronglyMeasurable v) {μ : Measure ℂ}
    (hb : ∀ k, ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φs k z)) ∂μ ≤ B) :
    ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂μ ≤ B := by
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (f := fun k z ↦ ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φs k z))) (fun k ↦ ?_)
    (.of_forall fun z i j hij ↦ ?_) (.of_forall fun z ↦ ?_)) hb
  · have := hΦ k
    have := hv.measurable
    fun_prop
  · refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    exact hanti z hij
  · exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      ((Real.continuous_exp.tendsto _).comp (hlim z).neg)) (.inr (by simp))

end AKMW.Dbar

end
