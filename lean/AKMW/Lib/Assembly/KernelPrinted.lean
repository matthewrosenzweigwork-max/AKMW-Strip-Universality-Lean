module

public import AKMW.Lib.Assembly.Kernels

/-!
# Printed claims in the proof of the kernel convergence (paper 1354-1367, 1562-1580)

The proof of `KernelSeq.tendsto_LN` uses only the inequalities; the statements of the paper are
proved here: the reproducing property of `L^{(N)}`, the equality in (eq:upper), the positivity of
the limit of `‖χ_R f‖`, and its convergence to `‖f‖` as `R → ∞`.
-/

open MeasureTheory Filter Topology Set Metric Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Growth AKMW.Limit

section Reproducing

variable {Q : ℂ → EReal} {w : ℂ → ℝ≥0∞} {N : ℕ} {s : ℝ} {P : Fin N → ℂ[X]}

/-- (1355), first half: `L^{(N)}(·, v)` belongs to `𝒫_N`. -/
theorem exists_LN_eq_pull (Q : ℂ → EReal) (hP : IsOrthonormalPoly w N P) (a : ℂ) (s θ : ℝ)
    (v : ℂ) : ∃ q : ℂ[X], q.degree < N ∧ ∀ z, LN Q N a s θ P z v = pull Q N a s θ q z :=
  ⟨∑ j, conj (pull Q N a s θ (P j) v) • P j, degree_sum_smul_lt hP.1 _, fun z ↦ by
    rw [pull_sum, LN]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

/-- (1355), second half: `L^{(N)}` is the reproducing kernel of `𝒫_N` in `L²(M_N dA)`. -/
theorem integral_LN_mul_pull (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) {q : ℂ[X]}
    (hq : q.degree < N) (z : ℂ) :
    ∫ v, pull Q N a s θ q v * LN Q N a s θ P z v ∂area.withDensity (MN Q w N a s θ) =
      pull Q N a s θ q z := by
  obtain ⟨c, rfl⟩ := exists_eq_sum hw hP hq
  set μ := area.withDensity (MN Q w N a s θ)
  set f : Fin N → ℂ → ℂ := fun j ↦ pull Q N a s θ (P j) with hf
  have hL (j : Fin N) : MemLp (f j) 2 μ := memLp_pull hw hfin hP Q a hs θ j
  have hint (i j : Fin N) : Integrable (fun v ↦ f i v * conj (f j v)) μ :=
    (hL i).integrable_mul (hL j).star
  have hon (i j : Fin N) : ∫ v, f i v * conj (f j v) ∂μ = if i = j then 1 else 0 := by
    rw [integral_withDensity_MN hw hfin]
    exact integral_pull_orthonormal Q hP a hs θ i j
  have h1 (v : ℂ) : pull Q N a s θ (∑ j, c j • P j) v * LN Q N a s θ P z v =
      ∑ i, ∑ j, c i * f j z * (f i v * conj (f j v)) := by
    rw [pull_sum, LN, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [hf]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _,
    pull_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  simp_rw [integral_const_mul, hon]
  simp [hf]

end Reproducing

section Cutoff

variable {S : Set ℝ} {b : ℝ → ℂ} {χ : ℝ → ℂ → ℝ}

theorem ofReal_mLim_pos (lam : ℝ≥0∞) {z : ℂ} (hz : z ∈ strip S) :
    0 < ENNReal.ofReal (mLim S lam z) := by
  rw [ENNReal.ofReal_pos, mLim]
  split_ifs
  · rw [indicator_of_mem hz]; exact Real.exp_pos _
  · exact Real.exp_pos _

/-- (1570): for `f ≠ 0` in the core and `B_R ∩ S_I° ≠ ∅` the limit `‖χ_R f‖_{L²(m_λ dA)}` is
strictly positive. -/
theorem wnorm_cutoff_pos (hS : IsStripInterval S) (lam : ℝ≥0∞) (hb : IsCore S b)
    (hb0 : transform S b ≠ 0) {R : ℝ} (hc : Continuous (χ R)) (h1 : ∀ z ∈ ball (0 : ℂ) R, χ R z = 1)
    (hR : (ball (0 : ℂ) R ∩ interior (strip S)).Nonempty) :
    0 < wnorm (fun v ↦ ENNReal.ofReal (mLim S lam v)) (fun v ↦ χ R v * transform S b v) := by
  have hd := hb.differentiable hS
  have hfc := hd.continuous
  set V := ball (0 : ℂ) R ∩ interior (strip S) with hV
  have hVo : IsOpen V := isOpen_ball.inter isOpen_interior
  -- `f` does not vanish identically on `V`
  obtain ⟨z₀, hz₀, hne⟩ : ∃ z ∈ V, transform S b z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z₁, hz₁⟩ := hR
    refine hb0 (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := z₁)
      (hd.differentiableOn.analyticOnNhd isOpen_univ) (fun _ _ ↦ analyticAt_const) ?_)
    filter_upwards [hVo.mem_nhds hz₁] with z hz using hcon z hz
  have hm := Fourier.measurable_mLim hS.measurableSet lam
  rw [pos_iff_ne_zero]
  intro h0
  have h2 : ∫⁻ z, ‖(χ R z : ℂ) * transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area = 0 := by
    rw [← wnorm_sq (fun v ↦ ENNReal.ofReal (mLim S lam v)), h0]; simp
  rw [lintegral_eq_zero_iff (by have := hc.measurable; have := hfc.measurable; fun_prop)] at h2
  have hW : IsOpen (V ∩ {z | transform S b z ≠ 0}) := hVo.inter (isOpen_ne_fun hfc continuous_const)
  have h3 : area (V ∩ {z | transform S b z ≠ 0}) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 h2)
    intro h4
    have h5 : ‖(χ R z : ℂ) * transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) = 0 := h4
    rw [h1 z hz.1.1, Complex.ofReal_one, one_mul] at h5
    exact mul_ne_zero (pow_ne_zero 2 (eNorm_ne_zero.2 hz.2))
      (ofReal_mLim_pos lam (interior_subset hz.1.2)).ne' h5
  rw [Limit.area_apply_eq_zero] at h3
  exact (hW.measure_pos volume ⟨z₀, hz₀, hne⟩).ne' h3

/-- (1579-1580): `‖χ_R f‖_{L²(m_λ dA)} → ‖f‖_{L²(m_λ dA)}` as `R → ∞`, by dominated convergence. -/
theorem tendsto_wnorm_cutoff (hS : IsStripInterval S) (lam : ℝ≥0∞) (hb : IsCore S b)
    (hc : ∀ R > 0, Continuous (χ R)) (h1 : ∀ R > 0, ∀ z ∈ ball (0 : ℂ) R, χ R z = 1)
    (h01 : ∀ R > 0, ∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) :
    Tendsto (fun R ↦ wnorm (fun v ↦ ENNReal.ofReal (mLim S lam v))
      (fun v ↦ χ R v * transform S b v)) atTop
      (𝓝 (wnorm (fun v ↦ ENNReal.ofReal (mLim S lam v)) (transform S b))) := by
  have hf := (hb.differentiable hS).continuous.measurable
  have hm := Fourier.measurable_mLim hS.measurableSet lam
  refine ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp ?_
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun z ↦ ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z)) ?_ ?_ ?_
    (ae_of_all _ fun z ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have := (hc R hR).measurable
    fun_prop
  · filter_upwards [eventually_gt_atTop 0] with R hR
    refine ae_of_all _ fun z ↦ ?_
    gcongr
    rw [eNorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (h01 R hR z).1]
    exact ENNReal.ofReal_le_one.2 (h01 R hR z).2
  · rw [Fourier.lintegral_transform hS.measurableSet lam hb.measurable
      (Fourier.gaussSq_lt_top hS (hb.bnormSq_lt_top hS lam))]
    exact (hb.bnormSq_lt_top hS lam).ne
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖z‖, eventually_gt_atTop 0] with R hR hR0
    rw [h1 R hR0 z (mem_ball_zero_iff.2 hR), Complex.ofReal_one, one_mul]

end Cutoff

namespace KernelSeq

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {n : ℕ → ℕ} {lam : ℕ → ℝ≥0∞}
  {lamInf : ℝ≥0∞} {a : ℕ → ℂ} {θ : ℕ → ℝ} {S : Set ℝ} {P : ∀ j, Fin (n j) → ℂ[X]}

/-- (1354-1367), with the equality of (eq:upper): along a subsequence that realizes the lim sup
the extremal functions converge locally uniformly to some `f` in the unit ball of `ℋ_λ`, and
`lim sup L^{(N)}(z, z) = |f(z)|² ≤ L_λ(z, z)`. -/
theorem limsup_diagN_eq (H : KernelSeq Q σ D p n lam lamInf a θ S P) (z : ℂ) :
    ∃ q : ℕ → ℂ[X], (∀ j, (q j).degree < n j ∧
        ∫⁻ Z, ‖(q j).eval Z‖ₑ ^ 2 * weight Q σ D (n j) (lam j) Z ∂area ≤ 1 ∧ (1 ≤ n j →
          ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (q j) z‖ ^ 2 =
            diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z)) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lamInf b ≤ 1 ∧
        TendstoLocallyUniformly (fun i ↦ pull Q (n (m i)) (a (m i))
          (scale (fieldLap Q p) (n (m i))) (θ (m i)) (q (m i))) (transform S b) atTop ∧
        limsup (fun j ↦ ENNReal.ofReal
          (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z)) atTop =
            ‖transform S b z‖ₑ ^ 2 ∧
        ‖transform S b z‖ₑ ^ 2 ≤ ENNReal.ofReal (Lker S lamInf z z).re := by
  obtain ⟨C, hC, A, hA, -, hnormal⟩ :=
    polynomial_growth_along H.setting H.hp H.hc H.hn H.ha θ H.hS H.harea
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
  choose q hq using hex
  refine ⟨q, hq, ?_⟩
  obtain ⟨hsub, hlimit⟩ := hnormal lam lamInf (H.hset.imp id And.right) H.hlam q
    (fun j ↦ (hq j).1) fun j ↦ (hq j).2.1
  set L : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal
    (diagN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) z) with hL
  obtain ⟨x, hx1, hx2⟩ := exists_seq_tendsto_limsup (f := atTop) (u := L)
  obtain ⟨φ, hφ, hxφ⟩ := strictMono_subseq_of_tendsto_atTop hx2
  obtain ⟨k, hk, f, hf⟩ := hsub (x ∘ φ) hxφ
  obtain ⟨hfd, hfg, hfn⟩ := hlimit (x ∘ φ ∘ k) (hxφ.comp hk) f hf
  obtain ⟨b, hb, hb1, rfl⟩ := Fourier.exists_transform_eq H.hS lamInf hfd hfg hfn
  have h1 : Tendsto (fun i ↦ L (x (φ (k i)))) atTop (𝓝 (limsup L atTop)) :=
    hx1.comp (hφ.comp hk).tendsto_atTop
  have h2 : Tendsto (fun i ↦ L (x (φ (k i)))) atTop (𝓝 (‖transform S b z‖ₑ ^ 2)) := by
    have h3 := (ENNReal.continuous_pow 2).tendsto _ |>.comp
      ((tendstoLocallyUniformlyOn_univ.2 hf).tendsto_at (mem_univ z)).eNorm
    refine h3.congr' ?_
    filter_upwards [(hxφ.comp hk).tendsto_atTop.eventually H.one_le] with i hi
    have h4 := (hq (x (φ (k i)))).2.2 hi
    simp only [hL, Function.comp_apply]
    rw [← h4, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ⟨x ∘ φ ∘ k, hxφ.comp hk, b, hb, hb1, hf, tendsto_nhds_unique h1 h2,
    (enorm_transform_sq_le_diag H.hS lamInf hb z).trans (mul_le_of_le_one_right' hb1)⟩

end KernelSeq

end AKMW.Assembly

end
