module

public import AKMW.Lib.Growth.PointBound
public import AKMW.Lib.Growth.Normal
public import AKMW.Defs.MLim
public import AKMW.Defs.Weight

/-!
# Proposition `prop:compact` (1089-1104) along particle numbers `n j → ∞`

The subsequence form of the main theorem uses this version; the printed statement is `n j = j`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal symmDiff ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

theorem differentiable_pull (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Polynomial ℂ) :
    Differentiable ℂ (pull Q N a s θ P) := by
  have h1 : Differentiable ℂ (chart a s θ) := by unfold chart; fun_prop
  unfold pull
  exact ((P.differentiable.comp h1).const_mul _).mul differentiable_HN.neg.cexp

/-- (1107-1109): `w_N = e^{-N Q}` almost everywhere on `D`. -/
theorem weight_eq_on (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) {lam : ℝ≥0∞}
    (hlam : FreeSetting Q σ D ∨ lam = ⊤) (N : ℕ) :
    ∀ᵐ z ∂area.restrict D, weight Q σ D N lam z = expWeight Q N z := by
  have hD := measurableSet_of_setting hset
  by_cases hl : lam = ⊤
  · filter_upwards [ae_restrict_mem hD] with z hz
    rw [weight, ite_eq_left hl, indicator_of_mem hz]
  · have h := hlam.resolve_right hl
    filter_upwards [((Potential.hatQ_bounds (.inl h)).2.2.2.2.1 h).2] with z hz
    have h1 := h.isMinimizer.hatQ_eq z
    rw [weight, ite_eq_right hl, expWeight, expWeight, interp, ← hz, h1, ← EReal.coe_sub, sub_self,
      EReal.coe_zero, mul_zero, add_zero]

/-- (1107-1109): the normalization for `w_N` implies the one on `D`. -/
theorem lintegral_droplet_le (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) {lam : ℝ≥0∞}
    (hlam : FreeSetting Q σ D ∨ lam = ⊤) {N : ℕ} {P : Polynomial ℂ}
    (h : ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area ≤ 1) :
    ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 := by
  refine le_trans (le_of_eq ?_) ((setLIntegral_le_lintegral D _).trans h)
  refine lintegral_congr_ae ?_
  filter_upwards [weight_eq_on hset hlam N] with z hz
  rw [hz]

/-- P1, `prop:compact` (1089-1104), along particle numbers `n j → ∞`. -/
theorem polynomial_growth_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 → ∀ z ∈ K,
          ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P z‖ *
            Real.exp (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z / 2) ≤
              C * (2 + ‖z‖) ^ A) ∧
      ∀ (lam : ℕ → ℝ≥0∞) (lamInf : ℝ≥0∞),
        (FreeSetting Q σ D ∨ ∀ j, lam j = ⊤) → Tendsto lam atTop (𝓝 lamInf) →
        ∀ P : ℕ → Polynomial ℂ, (∀ j, (P j).degree < n j) →
          (∀ j, ∫⁻ Z, ‖(P j).eval Z‖ₑ ^ 2 * weight Q σ D (n j) (lam j) Z ∂area ≤ 1) →
          (∀ m : ℕ → ℕ, StrictMono m → ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ f : ℂ → ℂ,
            TendstoLocallyUniformly (fun i ↦ pull Q (n (m (k i))) (a (m (k i)))
              (scale (fieldLap Q p) (n (m (k i)))) (θ (m (k i))) (P (m (k i)))) f atTop) ∧
          ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℂ → ℂ,
            TendstoLocallyUniformly (fun i ↦ pull Q (n (m i)) (a (m i))
              (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i))) f atTop →
            Differentiable ℂ f ∧
            (∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) ∧
            ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lamInf z) ∂area ≤ 1 := by
  obtain ⟨C, hC, A, hA, hbound⟩ := polynomial_bound_along hset hp hc hn ha θ hS harea
  refine ⟨C, hC, A, hA, hbound, fun lam lamInf hfree hlam P hdeg hP ↦ ?_⟩
  have hset' : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤) := by
    rcases hset with h | h
    · exact .inl h
    · exact hfree.imp id fun h1 ↦ ⟨h, h1⟩
  have hPD : ∀ j, ∫⁻ Z in D, ‖(P j).eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 := fun j ↦
    lintegral_droplet_le hset (hfree.imp id fun h ↦ h j) (hP j)
  obtain ⟨hPsi, hL1, hint, -, hB⟩ :=
    limit_potential_along hset' hp hc hn ha θ hS harea hlam
  constructor
  · -- the functions form a normal family (1220-1221)
    intro m hm
    refine exists_subseq_tendsto (F := fun i ↦ pull Q (n (m i)) (a (m i))
      (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i))) (fun i ↦ differentiable_pull _ _ _ _ _)
      fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hcont : Continuous (PsiLim S) := continuous_PsiLim S
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨C * (2 + |R|) ^ A * Real.exp ((|B| + 1) / 2), ?_⟩
    filter_upwards [hm.tendsto_atTop.eventually (hbound K hK),
      hm.tendsto_atTop.eventually (uniform_of_locallyUniform hPsi R one_pos)] with i h1 h2 z hz
    have h3 := h1 (P (m i)) (hdeg _) (hPD _) z hz
    have h4 := (abs_le.1 (h2 z (hR z hz))).2
    have h5 := (le_abs_self _).trans ((hB z hz).trans (le_abs_self B))
    set Ψ := PsiN Q σ (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i))) (θ (m i)) z
    have h6 : ‖z‖ ≤ |R| := (hR z hz).trans (le_abs_self R)
    calc ‖pull Q (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i)) z‖
        = ‖pull Q (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i)) z‖ *
            Real.exp (-Ψ / 2) * Real.exp (Ψ / 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ C * (2 + ‖z‖) ^ A * Real.exp (Ψ / 2) := by gcongr
      _ ≤ C * (2 + |R|) ^ A * Real.exp ((|B| + 1) / 2) := by
          gcongr
          linarith
  · -- the limits (1221-1229)
    intro m hm f hf
    have hmt := hm.tendsto_atTop
    refine ⟨differentiable_of_tendsto (fun i ↦ differentiable_pull _ _ _ _ _) hf, fun z ↦ ?_, ?_⟩
    · have h1 := ((tendstoLocallyUniformlyOn_univ.2 hf).tendsto_at (mem_univ z)).norm
      have h2 := ((tendstoLocallyUniformlyOn_univ.2 hPsi).tendsto_at (mem_univ z)).comp hmt
      have h3 := h1.mul ((Real.continuous_exp.tendsto _).comp ((h2.neg).div_const 2))
      refine le_of_tendsto h3 ?_
      filter_upwards [hmt.eventually (hbound {z} isCompact_singleton)] with i h4
      exact h4 (P (m i)) (hdeg _) (hPD _) z rfl
    · refine lintegral_le_of_closedBall fun R ↦ ?_
      have hK := isCompact_closedBall (0 : ℂ) (R : ℝ)
      obtain ⟨B, hB'⟩ := hB _ hK
      refine lintegral_limit_le_one (W := fun i ↦ MN Q (weight Q σ D (n (m i)) (lam (m i)))
        (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i))) (θ (m i)))
        (fun i ↦ (differentiable_pull _ _ _ _ _).continuous) hf hK ((hL1 _ hK).comp hmt) ?_
        (hmt.eventually hB') fun i ↦ ?_
      · filter_upwards [hmt.eventually (hint _ hK).1] with i hi
        exact (hi.sub (hint _ hK).2).aestronglyMeasurable
      · by_cases hN : 0 < n (m i)
        · rw [(pull_isometry (σ := σ) (weight Q σ D (n (m i)) (lam (m i))) (n (m i)) (a (m i))
            (scale_pos hc hN) (θ (m i)) (P (m i))).1]
          exact hP _
        · have h0 : P (m i) = 0 := by
            have h1 := hdeg (m i)
            rw [Nat.eq_zero_of_not_pos hN, Nat.cast_zero] at h1
            exact Polynomial.degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 h1)
          simp [h0, pull]

end AKMW.Growth

end
