module

public import AKMW.Lib.Limit.Core
public import AKMW.Defs.MN
public import AKMW.Defs.Weight
public import AKMW.Defs.MLim

/-!
# The rescaled weights `M_N` near the origin (1052-1062)

On the preimage of `U`: `M_N = e^{-Ψ_N - λ (V_N - Ψ_N)}` for `λ < ∞`, `M_N = 1_{D_N} e^{-V_N}` for
`λ = ∞`, and `M_N ≤ e^{-Ψ_N}` almost everywhere.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {c s θ : ℝ} {N : ℕ} {a z : ℂ} {lam : ℝ≥0∞}

theorem exp_mul_expWeight {V : ℂ → EReal} {Z : ℂ} {v h : ℝ} (hv : V Z = v) :
    ENNReal.ofReal (Real.exp h) * expWeight V N Z = ENNReal.ofReal (Real.exp (h - N * v)) := by
  have e : -((N : EReal) * V Z) = ((-(N * v) : ℝ) : EReal) := by
    rw [hv, EReal.coe_neg, EReal.coe_mul]; rfl
  rw [expWeight, e, EReal.exp_coe, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  rfl

theorem Near.MN_top (H : Near Q σ D c U) (hz : chart a s θ z ∈ U) :
    MN Q (weight Q σ D N ⊤) N a s θ z =
      (rescaledSet D a s θ).indicator (fun z ↦ ENNReal.ofReal (Real.exp (-VN Q N a s θ z))) z := by
  rw [MN, weight, if_pos rfl]
  by_cases hD : chart a s θ z ∈ D
  · have h2 : z ∈ rescaledSet D a s θ := hD
    rw [indicator_of_mem hD, indicator_of_mem h2, exp_mul_expWeight (H.Q_coe hz), VN, neg_sub]
  · have h2 : z ∉ rescaledSet D a s θ := hD
    rw [indicator_of_notMem hD, indicator_of_notMem h2, mul_zero]

theorem Near.MN_fin (H : Near Q σ D c U) (hz : chart a s θ z ∈ U) (hl : lam ≠ ⊤) :
    MN Q (weight Q σ D N lam) N a s θ z = ENNReal.ofReal (Real.exp
      (-PsiN Q σ N a s θ z - lam.toReal * (VN Q N a s θ z - PsiN Q σ N a s θ z))) := by
  have e : interp Q σ lam (chart a s θ z) = (((hatQ Q σ (chart a s θ z)).toReal +
      lam.toReal * ((Q (chart a s θ z)).toReal - (hatQ Q σ (chart a s θ z)).toReal) : ℝ) :
        EReal) := by
    rw [interp, EReal.coe_add, EReal.coe_mul, EReal.coe_sub, ← H.hatQ_coe hz, ← H.Q_coe hz,
      EReal.coe_ennreal_toReal hl]
  rw [MN, weight, if_neg hl, exp_mul_expWeight e, PsiN, VN]
  congr 2; ring

/-- `M_N = e^{-V_N}` almost everywhere on `D_N`, for every `λ`. -/
theorem Near.MN_eq_on (H : Near Q σ D c U) (hN : 0 < N) (a : ℂ) (θ : ℝ) (lam : ℝ≥0∞) :
    ∀ᵐ z ∂area, chart a (scale c N) θ z ∈ D ∩ U →
      MN Q (weight Q σ D N lam) N a (scale c N) θ z =
        ENNReal.ofReal (Real.exp (-VN Q N a (scale c N) θ z)) := by
  filter_upwards [H.PsiN_eq_VN hN a θ] with z hz hD
  by_cases hl : lam = ⊤
  · have h2 : z ∈ rescaledSet D a (scale c N) θ := hD.1
    rw [hl, H.MN_top hD.2, indicator_of_mem h2]
  · rw [H.MN_fin hD.2 hl, hz hD, sub_self, mul_zero, sub_zero]

theorem Near.PsiN_le_VN (H : Near Q σ D c U) (hN : 0 < N) (a : ℂ) (θ : ℝ)
    (hle : ∀ᵐ Z ∂area.restrict U, hatQ Q σ Z ≤ Q Z) :
    ∀ᵐ z ∂area, chart a (scale c N) θ z ∈ U →
      PsiN Q σ N a (scale c N) θ z ≤ VN Q N a (scale c N) θ z := by
  have h1 : area {Z | ¬(Z ∈ U → hatQ Q σ Z ≤ Q Z)} = 0 :=
    (ae_restrict_iff' H.measurableSet).1 hle
  have h2 : ∀ᵐ z ∂area, (chart a (scale c N) θ z ∈ U →
      hatQ Q σ (chart a (scale c N) θ z) ≤ Q (chart a (scale c N) θ z)) :=
    area_preimage_chart a (scale_pos H.c_pos hN).ne' θ h1
  filter_upwards [h2] with z hz hU
  have h3 := hz hU
  rw [H.hatQ_coe hU, H.Q_coe hU, EReal.coe_le_coe_iff] at h3
  rw [PsiN, VN]
  gcongr

/-- (451-452) in microscopic coordinates: `M_N ≤ e^{-Ψ_N}` almost everywhere. -/
theorem Near.MN_le (H : Near Q σ D c U) (hN : 0 < N) (a : ℂ) (θ : ℝ)
    (hle : (∀ᵐ Z ∂area.restrict U, hatQ Q σ Z ≤ Q Z) ∨ lam = ⊤) :
    ∀ᵐ z ∂area, chart a (scale c N) θ z ∈ U →
      MN Q (weight Q σ D N lam) N a (scale c N) θ z ≤
        ENNReal.ofReal (Real.exp (-PsiN Q σ N a (scale c N) θ z)) := by
  by_cases hl : lam = ⊤
  · filter_upwards [H.PsiN_eq_VN hN a θ] with z hz hU
    rw [hl, H.MN_top hU]
    by_cases hD : z ∈ rescaledSet D a (scale c N) θ
    · rw [indicator_of_mem hD, hz ⟨hD, hU⟩]
    · rw [indicator_of_notMem hD]; exact bot_le
  · filter_upwards [H.PsiN_le_VN hN a θ (hle.resolve_right hl)] with z hz hU
    rw [H.MN_fin hU hl]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_nonneg (ENNReal.toReal_nonneg (a := lam)) (sub_nonneg.2 (hz hU))
    linarith

theorem continuousOn_VN (H : Near Q σ D c U) :
    ContinuousOn (VN Q N a s θ) (chart a s θ ⁻¹' U) := by
  unfold VN
  refine ContinuousOn.sub (continuousOn_const.mul
    (H.c2.2.2.continuousOn.comp (continuous_chart a s θ).continuousOn fun z hz ↦ hz)) ?_
  exact (continuous_const.mul (continuous_re.comp differentiable_HN.continuous)).continuousOn

/-- Measurability of `M_N` on compact subsets of the preimage of `U`. -/
theorem Near.aestronglyMeasurable_MN (H : Near Q σ D c U) {C : Set ℂ} (hC : IsCompact C)
    (hU : ∀ z ∈ C, chart a s θ z ∈ U) :
    AEStronglyMeasurable (fun z ↦ (MN Q (weight Q σ D N lam) N a s θ z).toReal)
      (area.restrict C) := by
  have hCU : C ⊆ chart a s θ ⁻¹' U := hU
  have hV := (continuousOn_VN (N := N) (a := a) (s := s) (θ := θ) H).mono hCU
  have hP := (continuousOn_PsiN (N := N) (a := a) (s := s) (θ := θ) H).mono hCU
  have hDm : MeasurableSet (rescaledSet D a s θ) := (continuous_chart a s θ).measurable H.measD
  by_cases hl : lam = ⊤
  · have h1 : ContinuousOn (fun z ↦ Real.exp (-VN Q N a s θ z)) C :=
      Real.continuous_exp.comp_continuousOn hV.neg
    refine ((h1.aestronglyMeasurable hC.measurableSet).indicator hDm).congr ?_
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [hl, H.MN_top (hU z hz)]
    by_cases hD : z ∈ rescaledSet D a s θ
    · rw [indicator_of_mem hD, indicator_of_mem hD, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    · rw [indicator_of_notMem hD, indicator_of_notMem hD, ENNReal.toReal_zero]
  · have h1 : ContinuousOn (fun z ↦ Real.exp
        (-PsiN Q σ N a s θ z - lam.toReal * (VN Q N a s θ z - PsiN Q σ N a s θ z))) C :=
      Real.continuous_exp.comp_continuousOn (hP.neg.sub (continuousOn_const.mul (hV.sub hP)))
    refine (h1.aestronglyMeasurable hC.measurableSet).congr ?_
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [H.MN_fin (hU z hz) hl, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end AKMW.Limit

end
