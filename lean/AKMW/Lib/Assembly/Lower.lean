module

public import AKMW.Lib.Assembly.Upper
public import AKMW.Lib.Assembly.LowerTools
public import AKMW.Lib.Processes.LocalLimitLaw

/-!
# The lower bound on the diagonal (paper 1549-1586)

Approximation by weighted polynomials (`lem:approx`) gives `L_λ(z, z) ≤ lim inf L^{(N)}(z, z)`.
The approximation lemma is the explicit hypothesis `ApproxAlong`. The estimates are stated in
`[0, ∞]`, where the truncated subtraction is the positive part `(·)_+` of (eq:liminf).
-/

open MeasureTheory Filter Topology Set Metric Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Limit

/-- The annulus `A_R` (1436). -/
@[expose] def annulus (R : ℝ) : Set ℂ := {z | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}

theorem isClosed_annulus (R : ℝ) : IsClosed (annulus R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- The conclusion of `lem:approx` (1434-1448) along particle numbers `n j`, for the cutoff
functions `χ_R`. -/
@[expose] def ApproxAlong (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (p : ℂ) (n : ℕ → ℕ)
    (lam : ℕ → ℝ≥0∞) (a : ℕ → ℂ) (θ : ℕ → ℝ) (S : Set ℝ) (χ : ℝ → ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j : ℕ in atTop, ∀ b : ℝ → ℂ,
    ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S →
      ∃ P : ℂ[X], P.degree < n j ∧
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
              (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area

/-- `e_{N,R}` of (1560), and `e_R` of (1568) for the limit potential. -/
@[expose] noncomputable def eR (C : ℝ) (R : ℝ) (f : ℂ → ℂ) (Ψ : ℂ → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal C * ∫⁻ z in annulus R, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ z)) ∂area) ^
    (1 / 2 : ℝ)

/-- (eq:strong), 1347-1351. -/
theorem IsCore.lintegral_Psi_lt_top {S : Set ℝ} (hS : IsStripInterval S) {b : ℝ → ℂ}
    (hb : IsCore S b) :
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)) ∂area < ⊤ := by
  have h1 := Fourier.lintegral_transform hS.measurableSet 0 hb.measurable
    (Fourier.gaussSq_lt_top hS (hb.bnormSq_lt_top hS 0))
  simp only [Fourier.mLim_zero] at h1
  exact h1.trans_lt (hb.bnormSq_lt_top hS 0)

theorem IsCore.differentiable {S : Set ℝ} (hS : IsStripInterval S) {b : ℝ → ℂ}
    (hb : IsCore S b) : Differentiable ℂ (transform S b) :=
  Fourier.differentiable_transform hb.measurable
    (Fourier.gaussSq_lt_top hS (hb.bnormSq_lt_top hS 0))

theorem eR_ne_top {S : Set ℝ} (hS : IsStripInterval S) {b : ℝ → ℂ} (hb : IsCore S b) (C R : ℝ) :
    eR C R (transform S b) (PsiLim S) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((setLIntegral_le_lintegral _ _).trans_lt (hb.lintegral_Psi_lt_top hS)).ne)

/-- `e_R → 0` as `R → ∞` (1578). -/
theorem tendsto_eR {S : Set ℝ} (hS : IsStripInterval S) {b : ℝ → ℂ} (hb : IsCore S b) (C : ℝ) :
    Tendsto (fun R ↦ eR C R (transform S b) (PsiLim S)) atTop (𝓝 0) := by
  have hc : Continuous (PsiLim S) := continuous_PsiLim S
  have hf := (hb.differentiable hS).continuous.measurable
  have h1 : Tendsto (fun R : ℝ ↦ ∫⁻ z in annulus R,
      ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)) ∂area) atTop (𝓝 0) := by
    simp_rw [← lintegral_indicator (isClosed_annulus _).measurableSet]
    rw [← lintegral_zero (μ := area) (α := ℂ)]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun z ↦ ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)))
      (.of_forall fun R ↦ ?_) (.of_forall fun R ↦ ae_of_all _ fun z ↦ indicator_le_self _ _ z)
      (hb.lintegral_Psi_lt_top hS).ne (ae_of_all _ fun z ↦ ?_)
    · have := hc.measurable
      exact Measurable.indicator (by fun_prop) (isClosed_annulus R).measurableSet
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖z‖] with R hR
      exact (indicator_of_notMem (fun h : z ∈ annulus R ↦ absurd h.1 (not_le.2 hR)) _).symm
  have h2 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal C * ∫⁻ z in annulus R,
      ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)) ∂area) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofReal_ne_top)
  have h3 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  exact h3.comp h2

namespace KernelSeq

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {n : ℕ → ℕ} {lam : ℕ → ℝ≥0∞}
  {lamInf : ℝ≥0∞} {a : ℕ → ℂ} {θ : ℕ → ℝ} {S : Set ℝ} {P : ∀ j, Fin (n j) → ℂ[X]}
  {χ : ℝ → ℂ → ℝ} {Cχ C R : ℝ} {b : ℝ → ℂ}

theorem tendsto_eR_seq (H : KernelSeq Q σ D p n lam lamInf a θ S P) (C R : ℝ) (f : ℂ → ℂ) :
    Tendsto (fun j ↦ eR C R f (PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j))) atTop
      (𝓝 (eR C R f (PsiLim S))) := by
  obtain ⟨hPsi, -⟩ :=
    limit_potential_along H.hset H.hp H.hc H.hn H.ha θ H.hS H.harea H.hlam
  refine ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp
    (ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.ofReal_ne_top))
  refine tendsto_lintegral_exp (isClosed_annulus R).measurableSet (fun ε hε ↦ ?_) _
  filter_upwards [uniform_of_locallyUniform hPsi (2 * R) hε] with j hj z hz using hj z hz.2

/-- `‖χ_R f‖_{L²(M_N dA)} → ‖χ_R f‖_{L²(m_λ dA)}` for `R` fixed (1562-1565). -/
theorem tendsto_wnorm (H : KernelSeq Q σ D p n lam lamInf a θ S P) {g : ℂ → ℂ} (hg : Continuous g)
    {r : ℝ} (hgr : ∀ z, r < ‖z‖ → g z = 0) :
    Tendsto (fun j ↦ wnorm (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j)
      (scale (fieldLap Q p) (n j)) (θ j)) g) atTop
      (𝓝 (wnorm (fun z ↦ ENNReal.ofReal (mLim S lamInf z)) g)) := by
  obtain ⟨-, hL1, -⟩ :=
    limit_potential_along H.hset H.hp H.hc H.hn H.ha θ H.hS H.harea H.hlam
  have hK := isCompact_closedBall (0 : ℂ) r
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hset (M : ℂ → ℝ≥0∞) : ∫⁻ z, ‖g z‖ₑ ^ 2 * M z ∂area =
      ∫⁻ z in closedBall 0 r, ‖g z‖ₑ ^ 2 * M z ∂area := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hgr z (by simpa using hz)]
      simp
  unfold wnorm
  simp_rw [hset]
  refine ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp ?_
  refine tendsto_lintegral_weight (m := mLim S lamInf) measurableSet_closedBall ?_ ?_
    (Fourier.measurable_mLim H.hS.measurableSet _) (Fourier.mLim_nonneg S _) (hL1 _ hK)
    (B := ENNReal.ofReal (|B|) ^ 2) (by finiteness) fun z hz ↦ ?_
  · filter_upwards [H.one_le] with j hj using measurable_MN _ _ _ _ (H.measurable_weight hj)
  · filter_upwards [H.one_le] with j hj z using
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H.weight_ne_top hj _)
  · rw [← ofReal_norm]
    gcongr
    exact (hB z hz).trans (le_abs_self B)

/-- (eq:ev), 1552-1561: a polynomial approximation `h` of `f ∈ 𝒟` with
`|h(z) - f(z)| ≤ C_z e_{N,R}` and `‖h‖ ≤ ‖χ_R f‖ + e_{N,R}` in `L²(M_N dA)`. The constant `C_z` does
not depend on `R`, `f` and `N`. -/
theorem exists_approx (H : KernelSeq Q σ D p n lam lamInf a θ S P)
    (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R)
    (happ : ApproxAlong Q σ D p n lam a θ S χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R : ℝ, max R₀ (‖z‖ + 2) < R →
      ∀ᶠ j in atTop, ∀ b, IsCore S b → ∃ q : ℂ[X], q.degree < n j ∧
        ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q z - transform S b z‖ₑ ≤
          c * eR C R (transform S b)
            (PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) ∧
        wnorm (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j))
            (pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q) ≤
          wnorm (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j))
              (fun v ↦ χ R v * transform S b v) +
            eR C R (transform S b)
              (PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) := by
  obtain ⟨C, hC, R₀, hR₀, happ⟩ := happ
  obtain ⟨hPsi, -⟩ :=
    limit_potential_along H.hset H.hp H.hc H.hn H.ha θ H.hS H.harea H.hlam
  refine ⟨C, hC, R₀, hR₀, fun z ↦ ?_⟩
  have hcont : Continuous (PsiLim S) := continuous_PsiLim S
  obtain ⟨B, hB⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨ENNReal.ofReal (Real.exp (B + 1)) ^ (1 / 2 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, fun R hR ↦ ?_⟩
  have hR1 : R₀ ≤ R := (le_max_left _ _).trans hR.le
  have hR2 : ‖z‖ + 2 < R := (le_max_right _ _).trans_lt hR
  have hR3 : 0 < R := hR₀.trans_le hR1
  obtain ⟨hχ1, hχ2, -, -, -⟩ := hχ R hR3
  filter_upwards [happ R hR1, uniform_of_locallyUniform hPsi (‖z‖ + 1) one_pos, H.one_le]
    with j h1 h2 hj b hb
  obtain ⟨q, hq1, hq2, hq3⟩ := h1 b hb.1 hb.2.1 hb.2.2
  set h := pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q with hh
  set f := transform S b with hf
  set Ψ := PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) with hΨ
  set M := MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) with hM
  have hhd : Differentiable ℂ h := Growth.differentiable_pull _ _ _ _ _
  have hfd : Differentiable ℂ f := hb.differentiable H.hS
  refine ⟨q, hq1, ?_, ?_⟩
  · -- the submean inequality on the unit disc about `z`, where `χ_R = 1`
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, rpow_half_sq, eR, rpow_half_sq]
    calc ‖h z - f z‖ₑ ^ 2 ≤ ∫⁻ v in ball z 1, ‖h v - f v‖ₑ ^ 2 ∂area :=
          enorm_sq_le_lintegral_ball (hhd.sub hfd) z
      _ ≤ ∫⁻ v in ball z 1, ENNReal.ofReal (Real.exp (B + 1)) *
            (‖h v - χ R v * f v‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ v))) ∂area := by
          refine setLIntegral_mono' measurableSet_ball fun v hv ↦ ?_
          have hv1 : ‖v‖ < ‖z‖ + 1 := by
            have h3 : ‖v - z‖ < 1 := by rwa [← dist_eq_norm]
            linarith [norm_sub_norm_le v z]
          have hv2 : χ R v = 1 := hχ2 v (mem_ball_zero_iff.2 (by linarith))
          have hv3 := (abs_le.1 (h2 v hv1.le)).2
          have hv4 := (le_abs_self _).trans (hB v (ball_subset_closedBall hv))
          rw [hv2, Complex.ofReal_one, one_mul, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            ← Real.exp_add]
          refine le_mul_of_one_le_right' ?_
          rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
          linarith
      _ = ENNReal.ofReal (Real.exp (B + 1)) * ∫⁻ v in ball z 1,
            ‖h v - χ R v * f v‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Ψ v)) ∂area :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hq2
  · have hχc : Continuous fun v ↦ (χ R v : ℂ) * f v :=
      (Complex.continuous_ofReal.comp hχ1.continuous).mul hfd.continuous
    have h3 : h = (fun v ↦ (χ R v : ℂ) * f v) + fun v ↦ h v - χ R v * f v := by
      funext v; simp
    calc wnorm M h = wnorm M ((fun v ↦ (χ R v : ℂ) * f v) + fun v ↦ h v - χ R v * f v) := by
          rw [← h3]
      _ ≤ wnorm M (fun v ↦ (χ R v : ℂ) * f v) + wnorm M fun v ↦ h v - χ R v * f v :=
          wnorm_add_le (measurable_MN _ _ _ _ (H.measurable_weight hj)) hχc.measurable
            (hhd.continuous.sub hχc).measurable
      _ ≤ _ := by
          gcongr
          exact ENNReal.rpow_le_rpow hq3 (by norm_num)

/-- `|h(z)| ≤ L^{(N)}(z, z)^{1/2} ‖h‖` in `L²(M_N dA)` (1572). -/
theorem enorm_pull_le (H : KernelSeq Q σ D p n lam lamInf a θ S P) {j : ℕ} (hj : 1 ≤ n j)
    {q : ℂ[X]} (hq : q.degree < n j) (z : ℂ) :
    ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q z‖ₑ ≤
      ENNReal.ofReal
          (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ) *
        wnorm (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j))
          (pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, rpow_half_sq, wnorm_sq,
    (pull_isometry (σ := σ) (weight Q σ D (n j) (lam j)) (n j) (a j) (H.scale_pos hj) (θ j) q).1]
  exact enorm_pull_sq_le (H.measurable_weight hj) (H.weight_ne_top hj) (H.hP j hj) hq z

theorem liminf_sqrt_ne_top (H : KernelSeq Q σ D p n lam lamInf a θ S P) (z : ℂ) :
    liminf (fun j ↦ ENNReal.ofReal
      (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ)) atTop ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := H.exists_diagN_le (isCompact_singleton (x := z))
  have h1 : liminf (fun j ↦ ENNReal.ofReal
      (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ)) atTop ≤
      ENNReal.ofReal C ^ (1 / 2 : ℝ) := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hC] with j hj
    gcongr
    exact hj z rfl
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) h1

/-- (eq:liminf), 1562-1577, for `f ∈ 𝒟` and `R` fixed and large. -/
theorem le_liminf_sqrt (H : KernelSeq Q σ D p n lam lamInf a θ S P)
    (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R)
    (happ : ApproxAlong Q σ D p n lam a θ S χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R : ℝ, max R₀ (‖z‖ + 2) < R →
      ∀ b, IsCore S b →
        ‖transform S b z‖ₑ ≤ c * eR C R (transform S b) (PsiLim S) +
          liminf (fun j ↦ ENNReal.ofReal
            (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ)) atTop *
          (wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v)) (fun v ↦ χ R v * transform S b v) +
            eR C R (transform S b) (PsiLim S)) ∧
        (‖transform S b z‖ₑ - c * eR C R (transform S b) (PsiLim S)) /
          (wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v)) (fun v ↦ χ R v * transform S b v) +
            eR C R (transform S b) (PsiLim S)) ≤
          liminf (fun j ↦ ENNReal.ofReal
            (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ)) atTop := by
  obtain ⟨C, hC, R₀, hR₀, h1⟩ := H.exists_approx hχ happ
  refine ⟨C, hC, R₀, hR₀, fun z ↦ ?_⟩
  obtain ⟨c, hc, h2⟩ := h1 z
  refine ⟨c, hc, fun R hR b hb ↦ ?_⟩
  have hR3 : 0 < R := hR₀.trans ((le_max_left _ _).trans_lt hR)
  obtain ⟨hχ1, -, hχ3, -, -⟩ := hχ R hR3
  have hg : Continuous fun v ↦ (χ R v : ℂ) * transform S b v :=
    (Complex.continuous_ofReal.comp hχ1.continuous).mul (hb.differentiable H.hS).continuous
  have hg0 (v : ℂ) (hv : 2 * R < ‖v‖) : (χ R v : ℂ) * transform S b v = 0 := by
    have : v ∉ tsupport (χ R) := fun h ↦ by
      have := mem_ball_zero_iff.1 (hχ3 h)
      linarith
    rw [image_eq_zero_of_notMem_tsupport this]; simp
  have hX := H.tendsto_wnorm hg hg0
  have hXt : wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v))
      (fun v ↦ χ R v * transform S b v) ≠ ⊤ := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
      hg.continuousOn
    obtain ⟨-, -, hint, -⟩ :=
      limit_potential_along H.hset H.hp H.hc H.hn H.ha θ H.hS H.harea H.hlam
    have h3 := (hint _ (isCompact_closedBall (0 : ℂ) (2 * R))).2
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    calc ∫⁻ v, ‖(χ R v : ℂ) * transform S b v‖ₑ ^ 2 * ENNReal.ofReal (mLim S lamInf v) ∂area
        ≤ ∫⁻ v, (closedBall 0 (2 * R)).indicator
            (fun v ↦ ENNReal.ofReal |B| ^ 2 * ‖mLim S lamInf v‖ₑ) v ∂area := by
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ closedBall (0 : ℂ) (2 * R)
          · rw [indicator_of_mem hv, Real.eNorm_eq_ofReal (Fourier.mLim_nonneg S _ v),
              ← ofReal_norm]
            gcongr
            exact (hB v hv).trans (le_abs_self B)
          · rw [hg0 v (by simpa using hv)]; simp
      _ = ENNReal.ofReal |B| ^ 2 * ∫⁻ v in closedBall 0 (2 * R), ‖mLim S lamInf v‖ₑ ∂area := by
          rw [lintegral_indicator measurableSet_closedBall,
            lintegral_const_mul' _ _ (by finiteness)]
      _ < ⊤ := ENNReal.mul_lt_top (by finiteness) h3.hasFiniteIntegral
  have h4 : ‖transform S b z‖ₑ ≤ c * eR C R (transform S b) (PsiLim S) +
      liminf (fun j ↦ ENNReal.ofReal
        (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ)) atTop *
      (wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v)) (fun v ↦ χ R v * transform S b v) +
        eR C R (transform S b) (PsiLim S)) := by
    refine le_of_eventually_le hc (eR_ne_top H.hS hb C R) hXt (H.tendsto_eR_seq C R _) hX
      (H.liminf_sqrt_ne_top z) ?_
    filter_upwards [h2 R hR, H.one_le] with j h5 hj
    obtain ⟨q, hq1, hq2, hq3⟩ := h5 b hb
    set h := pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) q
    calc ‖transform S b z‖ₑ = ‖h z - (h z - transform S b z)‖ₑ := by rw [sub_sub_cancel]
      _ ≤ ‖h z‖ₑ + ‖h z - transform S b z‖ₑ := eNorm_sub_le
      _ = ‖h z - transform S b z‖ₑ + ‖h z‖ₑ := add_comm _ _
      _ ≤ _ := add_le_add hq2 ((H.enorm_pull_le hj hq1 z).trans (by gcongr))
  exact ⟨h4, ENNReal.div_le_of_le_mul (tsub_le_iff_left.2 h4)⟩

/-- The lower bound (1578-1586): `L_λ(z, z) ≤ lim inf L^{(N)}(z, z)`. -/
theorem le_liminf_diagN (H : KernelSeq Q σ D p n lam lamInf a θ S P)
    (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R)
    (happ : ApproxAlong Q σ D p n lam a θ S χ) (z : ℂ) :
    ENNReal.ofReal (Lker S lamInf z z).re ≤ liminf (fun j ↦ ENNReal.ofReal
      (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z)) atTop := by
  obtain ⟨C, hC, R₀, hR₀, h1⟩ := H.le_liminf_sqrt hχ happ
  obtain ⟨c, hc, h2⟩ := h1 z
  set ℓ := liminf (fun j ↦ ENNReal.ofReal
    (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) ^ (1 / 2 : ℝ)) atTop with hℓ
  have hℓt : ℓ ≠ ⊤ := H.liminf_sqrt_ne_top z
  have hsq : ℓ ^ 2 = liminf (fun j ↦ ENNReal.ofReal
      (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z)) atTop := by
    have h3 := (ENNReal.orderIsoRpow (1 / 2) (by norm_num)).liminf_apply (f := atTop)
      (u := fun j ↦ ENNReal.ofReal
        (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z))
    simp only [ENNReal.orderIsoRpow_apply] at h3
    rw [hℓ, ← h3, rpow_half_sq]
  rw [← hsq]
  refine diag_le_of_core H.hS lamInf z fun b hb ↦ ?_
  have h4 : wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v)) (transform S b) ^ 2 =
      bnormSq S lamInf b := by
    rw [wnorm_sq]
    exact Fourier.lintegral_transform H.hS.measurableSet lamInf hb.measurable
      (Fourier.gaussSq_lt_top H.hS (hb.bnormSq_lt_top H.hS lamInf))
  rw [← h4, ← mul_pow]
  gcongr
  -- let `R → ∞`
  have he := tendsto_eR H.hS hb C
  have h5 : Tendsto (fun R ↦ c * eR C R (transform S b) (PsiLim S) +
      ℓ * (wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v)) (transform S b) +
        eR C R (transform S b) (PsiLim S))) atTop
      (𝓝 (c * 0 + ℓ * (wnorm (fun v ↦ ENNReal.ofReal (mLim S lamInf v)) (transform S b) + 0))) :=
    (ENNReal.Tendsto.const_mul he (.inr hc)).add
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add he) (.inr hℓt))
  rw [mul_zero, zero_add, add_zero] at h5
  refine ge_of_tendsto h5 ?_
  filter_upwards [eventually_gt_atTop (max R₀ (‖z‖ + 2))] with R hR
  refine (h2 R hR b hb).1.trans ?_
  gcongr
  refine ENNReal.rpow_le_rpow (lintegral_mono fun v ↦ ?_) (by norm_num)
  have hR3 : 0 < R := hR₀.trans ((le_max_left _ _).trans_lt hR)
  have h6 := (hχ R hR3).2.2.2.1 v
  simp only
  gcongr
  rw [eNorm_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h6.1]
  exact ENNReal.ofReal_le_one.2 h6.2

end KernelSeq

end AKMW.Assembly

end
