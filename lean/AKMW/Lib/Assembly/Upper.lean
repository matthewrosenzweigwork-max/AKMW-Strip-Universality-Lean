module

public import AKMW.Lib.Assembly.Extremal
public import AKMW.Lib.Assembly.LimitKernel
public import AKMW.Lib.Fourier.Spectrum
public import AKMW.Lib.Processes.PartitionFinite

/-!
# The upper bound for the norm of point evaluation (paper 1354-1368)

`lim sup L^{(N)}(z, z) ≤ L_λ(z, z)`, and the diagonal is bounded on compact sets, uniformly in `N`.
Everything is stated along particle numbers `n j → ∞`.
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Growth AKMW.Limit

/-- The hypotheses of the main theorem along particle numbers `n j → ∞`, with orthonormal bases
`P j` of the polynomials of degree `< n j`. -/
structure KernelSeq (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (p : ℂ) (n : ℕ → ℕ)
    (lam : ℕ → ℝ≥0∞) (lamInf : ℝ≥0∞) (a : ℕ → ℂ) (θ : ℕ → ℝ) (S : Set ℝ)
    (P : ∀ j, Fin (n j) → ℂ[X]) : Prop where
  hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤)
  hp : p ∈ frontier D
  hc : 0 < fieldLap Q p
  hn : Tendsto n atTop atTop
  ha : Tendsto a atTop (𝓝 p)
  hS : IsStripInterval S
  harea : ConvergesInArea
    (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)
  hpos : ∀ j, lam j ≠ 0
  hlam : Tendsto lam atTop (𝓝 lamInf)
  hP : ∀ j, 1 ≤ n j → IsOrthonormalPoly (weight Q σ D (n j) (lam j)) (n j) (P j)

namespace KernelSeq

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {n : ℕ → ℕ} {lam : ℕ → ℝ≥0∞}
  {lamInf : ℝ≥0∞} {a : ℕ → ℂ} {θ : ℕ → ℝ} {S : Set ℝ} {P : ∀ j, Fin (n j) → ℂ[X]}

theorem setting (H : KernelSeq Q σ D p n lam lamInf a θ S P) :
    FreeSetting Q σ D ∨ LocalDroplet Q σ D := H.hset.imp id And.left

theorem regime (H : KernelSeq Q σ D p n lam lamInf a θ S P) (j : ℕ) :
    FreeSetting Q σ D ∨ lam j = ⊤ := H.hset.imp id fun h ↦ h.2 j

theorem measurable_weight (H : KernelSeq Q σ D p n lam lamInf a θ S P) {j : ℕ} (hj : 1 ≤ n j) :
    Measurable (weight Q σ D (n j) (lam j)) :=
  Processes.measurable_weight H.setting (H.regime j) hj (H.hpos j)

theorem weight_ne_top (H : KernelSeq Q σ D p n lam lamInf a θ S P) {j : ℕ} (hj : 1 ≤ n j) (z : ℂ) :
    weight Q σ D (n j) (lam j) z ≠ ∞ :=
  Processes.weight_ne_top H.setting (H.regime j) hj (H.hpos j) z

theorem one_le (H : KernelSeq Q σ D p n lam lamInf a θ S P) : ∀ᶠ j in atTop, 1 ≤ n j :=
  H.hn.eventually_ge_atTop 1

theorem scale_pos (H : KernelSeq Q σ D p n lam lamInf a θ S P) {j : ℕ} (hj : 1 ≤ n j) :
    0 < scale (fieldLap Q p) (n j) := Limit.scale_pos H.hc hj

/-- The diagonal is bounded on compact sets (1594-1595). -/
theorem exists_diagN_le (H : KernelSeq Q σ D p n lam lamInf a θ S P) {K : Set ℂ}
    (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ z ∈ K,
      diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z ≤ C := by
  obtain ⟨C, hC, A, hA, hbound, -⟩ :=
    polynomial_growth_along H.setting H.hp H.hc H.hn H.ha θ H.hS H.harea
  obtain ⟨hPsi, -⟩ :=
    limit_potential_along H.hset H.hp H.hc H.hn H.ha θ H.hS H.harea H.hlam
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hcont : Continuous (PsiLim S) := continuous_PsiLim S
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨(C * (2 + |R|) ^ A * Real.exp ((|B| + 1) / 2)) ^ 2, by positivity, ?_⟩
  filter_upwards [hbound K hK, uniform_of_locallyUniform hPsi R one_pos, H.one_le]
    with j h1 h2 hj z hz
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_extremal (Q := Q) (a := a j)
    (s := scale (fieldLap Q p) (n j)) (θ := θ j) (H.measurable_weight hj) (H.weight_ne_top hj)
    (H.hP j hj) z
  have h3 := h1 q hq1 (lintegral_droplet_le H.setting (H.regime j) hq2) z hz
  have h4 := (abs_le.1 (h2 z (hR z hz))).2
  have h5 := (le_abs_self _).trans ((hB z hz).trans (le_abs_self B))
  set Ψ := PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z
  have h6 : ‖z‖ ≤ |R| := (hR z hz).trans (le_abs_self R)
  rw [← hq3]
  gcongr
  calc ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q z‖
      = ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q z‖ *
          Real.exp (-Ψ / 2) * Real.exp (Ψ / 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ C * (2 + ‖z‖) ^ A * Real.exp (Ψ / 2) := by gcongr
    _ ≤ C * (2 + |R|) ^ A * Real.exp ((|B| + 1) / 2) := by
        gcongr
        linarith

/-- (eq:upper), 1354-1368: `lim sup L^{(N)}(z, z) ≤ L_λ(z, z)`. -/
theorem limsup_diagN_le (H : KernelSeq Q σ D p n lam lamInf a θ S P) (z : ℂ) :
    limsup (fun j ↦ ENNReal.ofReal
      (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z)) atTop ≤
        ENNReal.ofReal (Lker S lamInf z z).re := by
  by_contra hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hcon)
  obtain ⟨C, hC, A, hA, -, hnormal⟩ :=
    polynomial_growth_along H.setting H.hp H.hc H.hn H.ha θ H.hS H.harea
  -- the extremal functions
  have hex (j : ℕ) : ∃ q : ℂ[X], q.degree < n j ∧
      ∫⁻ Z, ‖q.eval Z‖ₑ ^ 2 * weight Q σ D (n j) (lam j) Z ∂area ≤ 1 ∧ (1 ≤ n j →
        ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q z‖ ^ 2 =
          diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) := by
    by_cases hj : 1 ≤ n j
    · obtain ⟨q, h1, h2, h3⟩ := exists_extremal (Q := Q) (a := a j)
        (s := scale (fieldLap Q p) (n j)) (θ := θ j) (H.measurable_weight hj) (H.weight_ne_top hj)
        (H.hP j hj) z
      exact ⟨q, h1, h2, fun _ ↦ h3⟩
    · exact ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, by simp, fun h ↦ absurd h hj⟩
  choose q hq1 hq2 hq3 using hex
  obtain ⟨hsub, hlimit⟩ := hnormal lam lamInf (H.hset.imp id And.right) H.hlam q hq1 hq2
  -- a subsequence along which the diagonal stays above `t`
  have hfr := frequently_lt_of_lt_limsup (by isBoundedDefault) ht2
  obtain ⟨m, hm, hmt⟩ := extraction_of_frequently_atTop (hfr.and_eventually H.one_le)
  obtain ⟨k, hk, f, hf⟩ := hsub m hm
  obtain ⟨hfd, hfg, hfn⟩ := hlimit (m ∘ k) (hm.comp hk) f hf
  obtain ⟨b, hb, hb1, rfl⟩ := Fourier.exists_transform_eq H.hS lamInf hfd hfg hfn
  have h1 : t ≤ ‖transform S b z‖ₑ ^ 2 := by
    have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp
      ((tendstoLocallyUniformlyOn_univ.2 hf).tendsto_at (mem_univ z)).enorm
    refine ge_of_tendsto' h2 fun i ↦ ?_
    obtain ⟨h3, h4⟩ := hmt (k i)
    refine h3.le.trans_eq ?_
    rw [← hq3 _ h4, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have h2 := enorm_transform_sq_le_diag H.hS lamInf hb z
  refine absurd (ht1.trans_le (h1.trans (h2.trans (mul_le_of_le_one_right' hb1)))) (lt_irrefl _)

end KernelSeq

end AKMW.Assembly

end
