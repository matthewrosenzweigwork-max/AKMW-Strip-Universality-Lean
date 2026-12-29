module

public import AKMW.Lib.Limit.W2q
public import AKMW.Lib.Limit.LimitPotential

/-!
# S1: the uniform interior `W^{2,q}` bound for `Ψ_N` (985-987, 1028-1034)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

/-- S1, along particle numbers `n j → ∞`. -/
theorem uniform_W2q_along {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞ → ℝ, (∀ q, 0 < C q) ∧ ∀ {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ},
      (FreeSetting Q σ D ∨ LocalDroplet Q σ D) → p ∈ frontier D → 0 < fieldLap Q p →
      ∀ {n : ℕ → ℕ}, Tendsto n atTop atTop →
      ∀ {a : ℕ → ℂ}, Tendsto a atTop (𝓝 p) → ∀ (θ : ℕ → ℝ) {S : Set ℝ}, IsStripInterval S →
      ConvergesInArea
        (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S) →
      ∃ C' : ℝ≥0∞ → ℝ, ∀ᶠ j : ℕ in atTop,
        let Ψ := PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
        let ΔΨ := lapPsiN Q D (fieldLap Q p) (n j) (a j) (θ j)
        (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (2 * R) →
          ∫ z, Ψ z * (Laplacian.laplacian φ : ℂ → ℝ) z = ∫ z, ΔΨ z * φ z) ∧
        ∃ (G : ℂ → ℂ →L[ℝ] ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
          TauCeti.HasWeakFDerivOn volume ⟨ball (0 : ℂ) R, isOpen_ball⟩ Ψ G ∧
          TauCeti.HasWeakFDerivOn volume ⟨ball (0 : ℂ) R, isOpen_ball⟩ G H ∧
          ∀ q : ℝ≥0∞, 1 < q → q < ⊤ →
            eLpNorm Ψ q (volume.restrict (ball 0 R)) + eLpNorm G q (volume.restrict (ball 0 R)) +
                eLpNorm H q (volume.restrict (ball 0 R)) ≤
              ENNReal.ofReal (C q) * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
                eLpNorm ΔΨ q (volume.restrict (ball 0 (2 * R)))) ∧
            ENNReal.ofReal (C q) * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
                eLpNorm ΔΨ q (volume.restrict (ball 0 (2 * R)))) ≤ ENNReal.ofReal (C' q) := by
  obtain ⟨C, hC0, hC⟩ := exists_interior_bound hR
  refine ⟨C, hC0, fun {Q σ D p} hset hp hc {n} hn {a} ha θ {S} hS harea ↦ ?_⟩
  obtain ⟨U, H⟩ := exists_seqData hset (densityNear_of_setting hset hp hc) hc hn ha θ hS harea
  obtain ⟨B, hB⟩ := H.exists_abs_PsiN_le (2 * R)
  refine ⟨fun q ↦ C q * ((volume (ball (0 : ℂ) (2 * R)) ^ q.toReal⁻¹).toReal * (|B| + 8)), ?_⟩
  filter_upwards [hB, H.eventually_mem (2 * R)] with j h1 h2
  intro Ψ ΔΨ
  have hU : ∀ z ∈ ball (0 : ℂ) (2 * R), chart (a j) (scale (fieldLap Q p) (n j)) (θ j) z ∈ U :=
    fun z hz ↦ h2.2 z (mem_ball_zero_iff.1 hz).le
  have hcont : ContinuousOn Ψ (ball 0 (2 * R)) := (continuousOn_PsiN H.near).mono hU
  have hmΨ : AEStronglyMeasurable Ψ (volume.restrict (ball 0 (2 * R))) :=
    hcont.aestronglyMeasurable measurableSet_ball
  have hmΔ : Measurable ΔΨ := measurable_lapPsiN H.near.measD
  have b1 : ∀ z ∈ ball (0 : ℂ) (2 * R), ‖Ψ z‖ ≤ |B| := fun z hz ↦
    (h1 z (mem_ball_zero_iff.1 hz).le).trans (le_abs_self B)
  have b2 : ∀ z ∈ ball (0 : ℂ) (2 * R), ‖ΔΨ z‖ ≤ 8 := fun z hz ↦ by
    rw [Real.norm_of_nonneg (lapPsiN_nonneg H.near (hU z hz))]
    exact lapPsiN_le H.near (hU z hz)
  have hlap : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 (2 * R) →
      ∫ z, Ψ z * (Laplacian.laplacian φ : ℂ → ℝ) z = ∫ z, ΔΨ z * φ z := fun φ hφ hφc hφs ↦
    integral_PsiN_laplacian H.near h2.1 hφ hφc fun z hz ↦ hU z (hφs hz)
  have P : Problem R Ψ ΔΨ :=
    { cont := hcont
      int := Integrable.mono' (g := fun _ ↦ |B|) (integrableOn_const measure_ball_lt_top.ne) hmΨ
        (ae_restrict_of_forall_mem measurableSet_ball b1)
      meas := hmΔ
      bdd := ⟨8, b2⟩
      eq := hlap }
  obtain ⟨G, W, hG, hW, hq⟩ := hC Ψ ΔΨ P
  refine ⟨hlap, G, W, hG, hW, fun q hq1 hq2 ↦ ⟨hq q hq1 hq2, ?_⟩⟩
  have hvt : volume (ball (0 : ℂ) (2 * R)) ^ q.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  have e1 := eLpNorm_le_of_ae_bound (p := q) hmΨ (ae_restrict_of_forall_mem measurableSet_ball b1)
  have e2 := eLpNorm_le_of_ae_bound (p := q)
    (hmΔ.aestronglyMeasurable (μ := volume.restrict (ball (0 : ℂ) (2 * R))))
    (ae_restrict_of_forall_mem measurableSet_ball b2)
  rw [Measure.restrict_apply_univ] at e1 e2
  rw [ENNReal.ofReal_mul (hC0 q).le, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hvt, ENNReal.ofReal_add (abs_nonneg B) (by norm_num), mul_add (volume _ ^ _)]
  exact mul_le_mul' le_rfl (add_le_add e1 e2)

end AKMW.Limit

end
