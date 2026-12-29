module

public import AKMW.Lib.Limit.MNLimit
public import AKMW.Defs.FreeSetting

/-!
# Lemma L3 along `n j → ∞` (972-1074)

The inputs from potential theory, Lemma L2 near `p` and `Q̂ ≤ Q` a.e. in the unrestricted
problem, are explicit hypotheses here; they are discharged in `LimitPotential.lean`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- The conclusion of Lemma L2 near `p`, without the Hölder clause. -/
@[expose] def DensityNear (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (p : ℂ) : Prop :=
  ∃ U, p ∈ U ∧ IsC2On Q U ∧ (∀ z ∈ U, 0 < fieldLap Q z) ∧
    σ.restrict U =
      (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
    (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
        ∫ z in D, 4 * fieldLap Q z * φ z ∂area) ∧
    (∀ᵐ z ∂area.restrict (D ∩ U), hatQ Q σ z = Q z) ∧
    ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U

theorem measurableSet_of_setting (h : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    MeasurableSet D := by
  rcases h with h | h
  · rw [h.droplet]; exact Measure.isClosed_support.measurableSet
  · exact h.compact.measurableSet

/-- The data of Lemma L3 on a small neighborhood of `p`. -/
theorem exists_seqData (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hL2 : DensityNear Q σ D p) (hc : 0 < fieldLap Q p)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ U, SeqData Q σ D p (fieldLap Q p) U n a θ S := by
  obtain ⟨U, hpU, hC2, hpos, hdens, hlap, heq, hcont⟩ := hL2
  have hDm := measurableSet_of_setting hset
  obtain ⟨V, hV⟩ : ∃ V, V = U ∩ fieldLap Q ⁻¹' Iio (2 * fieldLap Q p) := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hV]; exact (continuousOn_fieldLap hC2).isOpen_inter_preimage hC2.1 isOpen_Iio
  have hpV : p ∈ V := by rw [hV]; exact ⟨hpU, by simp only [mem_preimage, mem_Iio]; linarith⟩
  have hVU : V ⊆ U := by rw [hV]; exact inter_subset_left
  have hVU' : U ∩ V = V := inter_eq_right.2 hVU
  have hsub : area.restrict (D ∩ V) ≤ area.restrict (D ∩ U) :=
    Measure.restrict_mono (inter_subset_inter_right D hVU) le_rfl
  have hprob : IsProbabilityMeasure σ ∧ IsCompact σ.support := by
    rcases hset with h | h
    · exact ⟨h.equilibrium.prob, h.equilibrium.compact⟩
    · exact ⟨h.equilibrium.prob, h.equilibrium.compact⟩
  refine ⟨V, ⟨?_, rfl, hpV, hn, ha, hS, harea⟩⟩
  exact
    { c_pos := hc
      prob := hprob.1
      compact := hprob.2
      measD := hDm
      c2 := ⟨hVo, fun z hz ↦ hC2.2.1 z (hVU hz), hC2.2.2.mono hVU⟩
      pos := fun z hz ↦ hpos z (hVU hz)
      le := fun z hz ↦ by rw [hV] at hz; exact (mem_Iio.1 hz.2).le
      density := by
        have h1 := congrArg (fun μ : Measure ℂ ↦ μ.restrict V) hdens
        simp only [Measure.restrict_restrict hVo.measurableSet,
          restrict_withDensity hVo.measurableSet] at h1
        rw [inter_comm V U, hVU'] at h1
        rw [h1, inter_left_comm, inter_comm V U, hVU']
      laplacian := fun φ h1 h2 h3 ↦ hlap φ h1 h2 (h3.trans hVU)
      eq := ae_mono hsub heq
      cont := hcont.continuousOn.mono hVU
      area_pos := area_inter_pos hc hn ha θ hS harea (hVo.mem_nhds hpV) }

/-- Uniform convergence on discs gives convergence in `L¹` on compact sets. -/
theorem tendsto_lintegral_of_locallyUniform {F : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (h : TendstoLocallyUniformly F g atTop) {C : Set ℂ} (hC : IsCompact C) :
    Tendsto (fun j ↦ ∫⁻ z in C, ‖F j z - g z‖ₑ ∂area) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  have hAt : area C ≠ ⊤ := hC.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  wlog hεt : ε ≠ ⊤ generalizing ε
  · push Not at hεt; rw [hεt]; exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0∞, δ = ε / (area C + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact ENNReal.div_pos hε.ne' (by simp [hAt])
  have hδt : δ ≠ ⊤ := by rw [hδ]; exact ENNReal.div_ne_top hεt (by simp)
  filter_upwards [uniform_of_locallyUniform h R (ENNReal.toReal_pos hδ0.ne' hδt)] with j hj
  calc _ ≤ ∫⁻ _ in C, δ ∂area := setLIntegral_mono' hC.measurableSet fun z hz ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal hδt]
        exact ENNReal.ofReal_le_ofReal (hj z (hR z hz))
    _ = δ * area C := setLIntegral_const _ _
    _ ≤ δ * (area C + 1) := by gcongr; exact le_self_add
    _ ≤ ε := by rw [hδ, mul_comm]; exact ENNReal.mul_div_le

/-- L3, `lem:limit` (972-981), along particle numbers `n j → ∞`. The inputs are Lemma L2 near `p`
(`hL2`) and, for the unrestricted problem, `Q̂ ≤ Q` a.e. (`hvar`). -/
theorem limit_potential_of_density {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hL2 : DensityNear Q σ D p) (hvar : FreeSetting Q σ D → ∀ᵐ z ∂area, hatQ Q σ z ≤ Q z)
    (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    TendstoLocallyUniformly
      (fun j ↦ PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) (PsiLim S) atTop ∧
    (∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal -
        mLim S lamInf z‖ₑ ∂area) atTop (𝓝 0)) ∧
    (∀ C : Set ℂ, IsCompact C → (∀ᶠ j in atTop, IntegrableOn (fun z ↦
      (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal)
        C area) ∧ IntegrableOn (mLim S lamInf) C area) ∧
    (lamInf ≠ ⊤ → TendstoLocallyUniformly (fun j z ↦
      (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal)
      (mLim S lamInf) atTop) ∧
    ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z ≤
        ENNReal.ofReal B := by
  obtain ⟨U, H⟩ := exists_seqData (hset.imp id And.left) hL2 hc hn ha θ hS harea
  have hle : (∀ᵐ Z ∂area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ ∀ j, lam j = ⊤ :=
    hset.imp (fun h ↦ ae_restrict_of_ae (hvar h)) And.right
  refine ⟨H.PsiN_tendsto, fun C hC ↦ ?_, fun C hC ↦
    ⟨H.integrableOn_MN hle hC, integrableOn_mLim hS hC⟩, H.MN_tendsto_fin hlam, fun C hC ↦ ?_⟩
  · by_cases hl : lamInf = ⊤
    · subst hl; exact H.MN_tendsto_top hle hlam hC
    · exact tendsto_lintegral_of_locallyUniform (H.MN_tendsto_fin hlam hl) hC
  · obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    obtain ⟨B, -, hB⟩ := H.exists_MN_le hle R
    refine ⟨B, hB.mono fun j hj ↦ ?_⟩
    filter_upwards [ae_restrict_of_ae hj, ae_restrict_mem hC.measurableSet] with z h1 h2
    exact (h1 (hR z h2)).1

end AKMW.Limit

end
