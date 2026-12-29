module

public import AKMW.Lib.Processes.KPointDet
public import AKMW.Lib.Processes.KernelLimit
public import AKMW.Lib.Processes.LimitLaw
public import AKMW.Lib.Processes.VagueLaw
public import AKMW.Defs.LocalLimit

/-!
# Local limits from convergence of the kernels

The step from convergence of the holomorphic kernels `L^{(N)}` and of the weights `M_N` to
convergence of the rescaled point processes (paper 1606-1688), for a general sequence `n j` of
particle numbers: existence of the determinantal limit law, convergence in law and in total
variation on bounded Borel sets, and convergence of the `k`-point functions.
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal ComplexOrder

public section

namespace AKMW.Processes

open TauCeti

section Finite

variable {w : ℂ → ℝ≥0∞} {N : ℕ} {s : ℝ}

/-- The Gibbs measure is a probability measure if `0 < Z_N < ∞`. -/
theorem isProbabilityMeasure_gibbs (h0 : partition w N ≠ 0) (htop : partition w N ≠ ∞) :
    IsProbabilityMeasure (gibbs w N) := by
  refine ⟨?_⟩
  rw [gibbs, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem measurable_kPoint (hw : Measurable w) (N : ℕ) (a : ℂ) (s θ : ℝ) (k : ℕ) :
    Measurable (kPoint w N a s θ k) := by
  have h1 : Measurable fun (z : Fin k → ℂ) (i : Fin k) ↦ chart a s θ (z i) :=
    Measurable.of_eval fun i ↦
      (Limit.continuous_chart a s θ).measurable.comp (measurable_pi_apply i)
  exact (((measurable_marginal hw (N - k)).comp h1).const_mul _).ennreal_toReal

/-- The rescaled process is the law of a finite configuration with densities the `k`-point
functions (1606-1611). -/
theorem hasDensities_processLaw (hw : Measurable w) (h0 : partition w N ≠ 0)
    (htop : partition w N ≠ ∞) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    HasDensities (processLaw w N a s θ) (kPoint w N a s θ) where
  measurable k := measurable_kPoint hw N a s θ k
  nonneg k z := ENNReal.toReal_nonneg
  exists_law := by
    set g : (Fin N → ℂ) → Fin N → ℂ := fun x j ↦
      Complex.exp (-(θ * Complex.I)) * (x j - a) / s with hg
    have hgm : Measurable g := Measurable.of_eval fun j ↦ by
      have : Measurable fun x : Fin N → ℂ ↦ x j := measurable_pi_apply j
      exact ((this.sub_const a).const_mul _).div_const _
    have := isProbabilityMeasure_gibbs h0 htop
    refine ⟨N, (gibbs w N).map g, inferInstance, ?_, fun k F hF ↦ ?_⟩
    · rw [Measure.map_map PointMeasure.measurable_ofTuple hgm]
      rfl
    · have h1 : Measurable fun x : Fin N → ℂ ↦ ∑ e : Fin k ↪ Fin N, F (x ∘ e) :=
        Finset.measurable_fun_sum _ fun e _ ↦
          hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))
      rw [lintegral_map h1 hgm]
      exact kPoint_density hw h0 htop a hs θ k hF

end Finite

section Kernel

variable {N : ℕ} (Q : ℂ → EReal) (P : Fin N → ℂ[X]) (a : ℂ) (s θ : ℝ)

theorem continuous_pull (p : ℂ[X]) : Continuous (pull Q N a s θ p) := by
  unfold pull HN
  have h1 : Continuous fun z ↦ p.eval (chart a s θ z) :=
    p.continuous.comp (Limit.continuous_chart a s θ)
  fun_prop

theorem continuous_LN : Continuous fun x : ℂ × ℂ ↦ LN Q N a s θ P x.1 x.2 := by
  unfold LN
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_pull Q a s θ (P j)).comp continuous_fst).mul
    (Complex.continuous_conj.comp ((continuous_pull Q a s θ (P j)).comp continuous_snd))

/-- The kernels `L^{(N)}` are positive semidefinite. -/
theorem isPSD_LN : IsPSD (LN Q N a s θ P) := by
  intro k z
  have h1 : (Matrix.of fun i j ↦ LN Q N a s θ P (z i) (z j)) =
      (Matrix.of fun i l ↦ pull Q N a s θ (P l) (z i)) *
        (Matrix.of fun i l ↦ pull Q N a s θ (P l) (z i)).conjTranspose := by
    ext i j
    simp [Matrix.mul_apply, LN]
  rw [h1]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem measurable_MN {w : ℂ → ℝ≥0∞} (hw : Measurable w) : Measurable (MN Q w N a s θ) := by
  have h1 : Continuous (HN Q N a s θ) := by unfold HN; fun_prop
  have h2 : Measurable fun z ↦ w (chart a s θ z) :=
    hw.comp (Limit.continuous_chart a s θ).measurable
  exact (Complex.continuous_re.comp h1).measurable.const_mul 2 |>.exp.ennreal_ofReal.mul h2

end Kernel

section Limit

variable {P : ℕ → Measure (PointMeasure ℂ)} {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ}
  {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

/-- Convergence in `L¹` on bounded windows is convergence in `L¹_loc`. -/
theorem DensityLimit.convergesL1Loc (h : DensityLimit P ρ r) (k : ℕ) :
    ConvergesL1Loc (fun j ↦ ρ j k) (r k) := by
  intro C hC
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  set E := Metric.closedBall (0 : ℂ) R
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hEb : Bornology.IsBounded E := Metric.isBounded_closedBall
  have hCE : C ⊆ univ.pi fun _ ↦ E := fun z hz i _ ↦
    mem_closedBall_zero_iff.2 ((norm_le_pi_norm z i).trans (hR z hz))
  obtain ⟨B, -, hBρ, hBr⟩ := h.bound E hE hEb
  refine ⟨?_, (integrableOn_window (h.measurable k) hEb (hBr k)).mono_set hCE, ?_⟩
  · filter_upwards [hBρ, h.hasDensities] with j h1 h2
    exact (integrableOn_window (h2.measurable k) hEb (h1 k)).mono_set hCE
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto k E hE hEb)
      (fun _ ↦ zero_le) fun j ↦ lintegral_mono_set hCE

theorem convergesL1Loc_congr {k : ℕ} {f g : ℕ → (Fin k → ℂ) → ℝ} {f' : (Fin k → ℂ) → ℝ}
    (h : ConvergesL1Loc f f') (he : ∀ᶠ j in atTop, f j = g j) : ConvergesL1Loc g f' := by
  intro C hC
  obtain ⟨h1, h2, h3⟩ := h C hC
  refine ⟨?_, h2, h3.congr' ?_⟩
  · filter_upwards [h1, he] with j h4 h5
    rwa [← h5]
  · filter_upwards [he] with j h5
    rw [h5]

theorem tendstoLocallyUniformlyOn_congr {X : Type*} [TopologicalSpace X] {f g : ℕ → X → ℝ}
    {f' : X → ℝ} {U : Set X} (h : TendstoLocallyUniformlyOn f f' atTop U)
    (he : ∀ᶠ j in atTop, f j = g j) : TendstoLocallyUniformlyOn g f' atTop U := by
  intro u hu x hx
  obtain ⟨t, ht, h1⟩ := h u hu x hx
  refine ⟨t, ht, ?_⟩
  filter_upwards [h1, he] with j h2 h3
  rwa [← h3]

variable {m : ℕ → ℂ → ℝ} {L : ℕ → ℂ → ℂ → ℂ} {M : ℂ → ℝ} {Λ : ℂ → ℂ → ℂ}

/-- Locally uniform convergence of the determinants where the weights converge locally
uniformly (1636-1641). -/
theorem tendstoLocallyUniformlyOn_detK_weightedKernel (hm : ∀ᶠ j in atTop, ∀ z, 0 ≤ m j z)
    (hM : ∀ z, 0 ≤ M z)
    (hL : TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦ L j x.1 x.2) (fun x ↦ Λ x.1 x.2) atTop)
    (hΛ : Continuous fun x : ℂ × ℂ ↦ Λ x.1 x.2) {U : Set ℂ}
    (hU : TendstoLocallyUniformlyOn m M atTop U) (hMU : ContinuousOn M U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun j ↦ detK (weightedKernel (m j) (L j)) k)
      (detK (weightedKernel M Λ) k) atTop {z | ∀ i, z i ∈ U} := by
  have hev (i : Fin k) (x : Fin k → ℂ) : Tendsto (fun z : Fin k → ℂ ↦ z i)
      (𝓝[{z | ∀ i, z i ∈ U}] x) (𝓝[U] (x i)) :=
    ((continuous_apply i).continuousWithinAt).tendsto_nhdsWithin fun z hz ↦ hz i
  have h1 : detK (weightedKernel M Λ) k = fun z ↦ (∏ i, M (z i)) * detK Λ k z :=
    funext fun z ↦ detK_weightedKernel hM Λ z
  have hdc := continuous_detK hΛ k
  have hcont : ContinuousOn (detK (weightedKernel M Λ) k) {z | ∀ i, z i ∈ U} := by
    rw [h1]
    refine ContinuousOn.mul (continuousOn_finsetProd _ fun i _ z hz ↦ ?_) hdc.continuousOn
    exact (hMU (z i) (hz i)).tendsto.comp (hev i z)
  rw [tendstoLocallyUniformlyOn_iff_tendsto hcont]
  rw [tendstoLocallyUniformlyOn_iff_tendsto hMU] at hU
  have hd := tendstoLocallyUniformly_detK hL hΛ k
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_tendsto hdc.continuousOn] at hd
  intro x hx
  have h2 : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦ (∏ i, m y.1 (y.2 i)) * detK (L y.1) k y.2)
      (atTop ×ˢ 𝓝[{z | ∀ i, z i ∈ U}] x) (𝓝 ((∏ i, M (x i)) * detK Λ k x)) := by
    refine Tendsto.mul (tendsto_finsetProd _ fun i _ ↦ ?_) ?_
    · exact (hU (x i) (hx i)).comp (tendsto_fst.prodMk ((hev i x).comp tendsto_snd))
    · refine (hd x (mem_univ x)).mono_left (prod_mono_right _ ?_)
      exact nhdsWithin_mono x (subset_univ _)
  rw [h1]
  refine h2.congr' ?_
  filter_upwards [hm.prod_inl _] with y hy
  exact (detK_weightedKernel hy (L y.1) y.2).symm

/-- A law with the moments of the limit densities is determinantal. -/
theorem isDeterminantal_of_moments (h : KernelLimit m L M Λ) {P' : Measure (PointMeasure ℂ)}
    (hP' : ∀ (l n : ℕ) (B : Fin l → Set ℂ) (c : Fin n → Fin l), (∀ j, MeasurableSet (B j)) →
      (∀ j, Bornology.IsBounded (B j)) → Pairwise (Function.onFun Disjoint B) →
      ∫⁻ ξ, ξ.factorialCountMoment B c ∂P' = ∫⁻ z in univ.pi fun i ↦ B (c i),
        ENNReal.ofReal (detK (weightedKernel M Λ) n z) ∂Measure.pi fun _ ↦ area) :
    IsDeterminantal P' id (weightedKernel M Λ) area where
  measurable := measurable_id
  measurable_kernel := by
    have h1 : Measurable fun x : ℂ × ℂ ↦ M x.1 * M x.2 :=
      (h.measurable_limit.comp measurable_fst).mul (h.measurable_limit.comp measurable_snd)
    exact (Complex.measurable_ofReal.comp h1.sqrt).mul h.continuous_limit.measurable
  ae_det_nonneg n := ae_of_all _ fun x ↦
    ((h.isPSD_limit.weightedKernel h.limit_nonneg) n x).det_nonneg
  lintegral_factorialCountMoment B c hB hBc hd :=
    hP' _ _ B c hB (fun j ↦ isBounded_iff_isCompact_closure.2 (hBc j)) hd

end Limit

/-- The hypotheses on `M_N` and `L^{(N)}` in the form of `KernelLimit`. -/
theorem kernelLimit_of_tendsto {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞} {a : ℕ → ℂ} {s θ : ℕ → ℝ}
    {Q : ℂ → EReal} {P : ∀ j, Fin (n j) → ℂ[X]} {M : ℂ → ℝ} {Λ : ℂ → ℂ → ℂ}
    (hw : ∀ᶠ j in atTop, Measurable (w j))
    (hL : TendstoLocallyUniformly
      (fun j (x : ℂ × ℂ) ↦ LN Q (n j) (a j) (s j) (θ j) (P j) x.1 x.2) (fun x ↦ Λ x.1 x.2) atTop)
    (hM : Measurable M) (hM0 : ∀ z, 0 ≤ M z)
    (hMN : ∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal - M z‖ₑ ∂area) atTop (𝓝 0))
    (hB : ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (w j) (n j) (a j) (s j) (θ j) z ≤ ENNReal.ofReal B) :
    KernelLimit (fun j z ↦ (MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal)
      (fun j ↦ LN Q (n j) (a j) (s j) (θ j) (P j)) M Λ where
  measurable_weight := hw.mono fun j hj ↦ (measurable_MN Q (a j) (s j) (θ j) hj).ennreal_toReal
  weight_nonneg := Eventually.of_forall fun j z ↦ ENNReal.toReal_nonneg
  measurable_limit := hM
  limit_nonneg := hM0
  continuous_factor := Eventually.of_forall fun j ↦ continuous_LN Q (P j) (a j) (s j) (θ j)
  isPSD := Eventually.of_forall fun j ↦ isPSD_LN Q (P j) (a j) (s j) (θ j)
  tendsto_factor := hL
  tendsto_weight := hMN
  bound_weight C hC := by
    obtain ⟨B, hB⟩ := hB C hC
    refine ⟨max B 0, ?_⟩
    filter_upwards [hB] with j hj
    filter_upwards [hj] with z hz
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rwa [ENNReal.toReal_ofReal'] at h1

/-- Local limits from convergence of the kernels (1606-1688), for a general sequence `n j` of
particle numbers: if the holomorphic kernels `L^{(n j)}` converge to `Λ` locally uniformly and the
weights `M_{n j}` converge to `M` in `L¹_loc` with local bounds, then the rescaled processes
converge to a determinantal process with kernel `√(M(z) M(v)) Λ(z, v)`; the `k`-point functions
converge locally uniformly on `U^k` if the weights converge locally uniformly on `U`. -/
theorem localLimit_of_kernels {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞} {a : ℕ → ℂ} {s θ : ℕ → ℝ}
    {Q : ℂ → EReal} {P : ∀ j, Fin (n j) → ℂ[X]} {M : ℂ → ℝ} {Λ : ℂ → ℂ → ℂ} {U : Set ℂ}
    (hw : ∀ᶠ j in atTop, Measurable (w j)) (hfin : ∀ᶠ j in atTop, ∀ z, w j z ≠ ∞)
    (hs : ∀ᶠ j in atTop, 0 < s j) (hP : ∀ᶠ j in atTop, IsOrthonormalPoly (w j) (n j) (P j))
    (hL : TendstoLocallyUniformly
      (fun j (x : ℂ × ℂ) ↦ LN Q (n j) (a j) (s j) (θ j) (P j) x.1 x.2) (fun x ↦ Λ x.1 x.2) atTop)
    (hM : Measurable M) (hM0 : ∀ z, 0 ≤ M z)
    (hMN : ∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal - M z‖ₑ ∂area) atTop (𝓝 0))
    (hB : ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (w j) (n j) (a j) (s j) (θ j) z ≤ ENNReal.ofReal B)
    (hU : TendstoLocallyUniformlyOn
      (fun j z ↦ (MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal) M atTop U)
    (hMU : ContinuousOn M U) :
    LocalLimit n w a s θ (weightedKernel M Λ) U := by
  have hk := kernelLimit_of_tendsto hw hL hM hM0 hMN hB
  set m : ℕ → ℂ → ℝ := fun j z ↦ (MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal with hm
  set L : ℕ → ℂ → ℂ → ℂ := fun j ↦ LN Q (n j) (a j) (s j) (θ j) (P j) with hLdef
  -- the `k`-point functions are the determinants
  have hkp : ∀ᶠ j in atTop, ∀ k, detK (weightedKernel (m j) (L j)) k =
      kPoint (w j) (n j) (a j) (s j) (θ j) k := by
    filter_upwards [hw, hfin, hs, hP] with j h1 h2 h3 h4 k
    exact funext fun z ↦ (kPoint_eq_detK h1 h2 h4 Q (a j) h3 (θ j) k z).symm
  have hden : ∀ᶠ j in atTop, HasDensities (processLaw (w j) (n j) (a j) (s j) (θ j))
      fun k ↦ detK (weightedKernel (m j) (L j)) k := by
    filter_upwards [hw, hfin, hs, hP, hkp] with j h1 h2 h3 h4 h5
    obtain ⟨h6, h7, -⟩ := partition_and_density h1 h2 h4
    have h8 := hasDensities_processLaw h1 h6 h7 (a j) h3 (θ j)
    have h9 : (fun k ↦ detK (weightedKernel (m j) (L j)) k) =
        kPoint (w j) (n j) (a j) (s j) (θ j) := funext h5
    rwa [h9]
  have hdl := hk.densityLimit hden
  obtain ⟨P', hP', hTV, hmom⟩ := hdl.exists_limit_law
  refine ⟨P', isDeterminantal_of_moments hk hmom, convergesInLaw_of_locallyInTV
    (hden.mono fun j hj ↦ hj.isProbabilityMeasure) hTV, hTV, fun k _ ↦ ⟨?_, ?_⟩⟩
  · exact convergesL1Loc_congr (hdl.convergesL1Loc k) (hkp.mono fun j hj ↦ hj k)
  · exact tendstoLocallyUniformlyOn_congr (tendstoLocallyUniformlyOn_detK_weightedKernel
      hk.weight_nonneg hM0 hL hk.continuous_limit hU hMU k) (hkp.mono fun j hj ↦ hj k)

end AKMW.Processes

end
