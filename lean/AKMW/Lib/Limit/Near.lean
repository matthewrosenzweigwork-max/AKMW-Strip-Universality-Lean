module

public import AKMW.Lib.Limit.Kernel
public import AKMW.Lib.Potential.Eintegral
public import AKMW.Lib.Potential.FiniteParts
public import AKMW.Defs.HatQ
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The potential near `p`

`Near Q σ D c U` collects what Lemma L2 (911-913) gives on a small open set `U` around `p`. On `U`
the normalized potential is finite and equals `ℓ + 2 ∫ log |Z - W| dσ(W)` with a real constant.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

/-- The consequences of Lemma L2 on an open set `U` on which `0 < ΔQ ≤ 2 c`. -/
structure Near (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (c : ℝ) (U : Set ℂ) : Prop where
  c_pos : 0 < c
  prob : IsProbabilityMeasure σ
  compact : IsCompact σ.support
  measD : MeasurableSet D
  c2 : IsC2On Q U
  pos : ∀ z ∈ U, 0 < fieldLap Q z
  le : ∀ z ∈ U, fieldLap Q z ≤ 2 * c
  density : σ.restrict U =
    (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z))
  laplacian : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
      ∫ z in D, 4 * fieldLap Q z * φ z ∂area
  eq : ∀ᵐ z ∂area.restrict (D ∩ U), hatQ Q σ z = Q z
  cont : ContinuousOn (fun z ↦ (hatQ Q σ z).toReal) U
  area_pos : 0 < area (D ∩ U)

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {c : ℝ}

theorem Near.measurableSet (H : Near Q σ D c U) : MeasurableSet U := H.c2.1.measurableSet

/-- `σ` has density at most `2 c` on `U`. -/
theorem Near.restrict_le (H : Near Q σ D c U) :
    σ.restrict U ≤ ENNReal.ofReal (2 * c) • area.restrict U := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [H.density, withDensity_apply _ hE, Measure.restrict_restrict hE, Measure.smul_apply,
    Measure.restrict_apply hE, smul_eq_mul, ← setLIntegral_const]
  have hm : MeasurableSet (E ∩ (D ∩ U)) := hE.inter (H.measD.inter H.measurableSet)
  calc _ ≤ ∫⁻ _ in E ∩ (D ∩ U), ENNReal.ofReal (2 * c) ∂area :=
        setLIntegral_mono' hm fun z hz ↦ ENNReal.ofReal_le_ofReal (H.le z hz.2.2)
    _ ≤ _ := lintegral_mono_set (inter_subset_inter_right E inter_subset_right)

theorem Near.singleton (H : Near Q σ D c U) {Z : ℂ} (hZ : Z ∈ U) : σ {Z} = 0 := by
  have h := H.restrict_le {Z}
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton Z),
    Measure.restrict_apply (measurableSet_singleton Z), inter_eq_left.2 (singleton_subset_iff.2 hZ),
    show area {Z} = 0 from area_apply_eq_zero.2 (measure_singleton Z), smul_zero] at h
  exact le_antisymm h bot_le

/-- The logarithm is integrable for `σ` with pole in `U`. -/
theorem Near.integrable_log (H : Near Q σ D c U) {Z : ℂ} (hZ : Z ∈ U) :
    Integrable (fun W ↦ Real.log ‖Z - W‖) σ := by
  have := H.prob
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 H.c2.1 Z hZ
  obtain ⟨R, hR, hae⟩ := Potential.exists_ae_norm_le H.compact
  have hm : Measurable fun W : ℂ ↦ Real.log ‖Z - W‖ := Real.measurable_log.comp (by fun_prop)
  rw [← integrableOn_univ, ← union_compl_self (ball Z r)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun W : ℂ ↦ Real.log ‖Z - W‖) (ball Z r) area :=
      ((TauCeti.locallyIntegrable_log_norm_sub (μ := area) Z).integrableOn_isCompact
        (isCompact_closedBall Z r)).mono_set ball_subset_closedBall
    have h2 : σ.restrict (ball Z r) ≤ ENNReal.ofReal (2 * c) • area.restrict (ball Z r) := by
      have := Measure.restrict_mono_measure H.restrict_le (ball Z r)
      rwa [Measure.restrict_smul, Measure.restrict_restrict measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hrU] at this
    exact (h1.smul_measure ENNReal.ofReal_ne_top).mono_measure h2
  · refine Integrable.of_bound (C := |Real.log r| + (‖Z‖ + R)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball.compl] with W h1 h2
    have h3 : r ≤ ‖Z - W‖ := by simpa [dist_eq_norm, norm_sub_rev] using h2
    have h4 : ‖Z - W‖ ≤ ‖Z‖ + R := (norm_sub_le _ _).trans (by linarith)
    have h5 : Real.log r ≤ Real.log ‖Z - W‖ := Real.log_le_log hr h3
    have h6 : Real.log ‖Z - W‖ ≤ ‖Z - W‖ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.norm_eq_abs, abs_le]
    have h7 := neg_abs_le (Real.log r)
    have h8 := abs_nonneg (Real.log r)
    constructor <;> linarith [norm_nonneg Z]

theorem Near.eintegral_elog (H : Near Q σ D c U) {Z : ℂ} (hZ : Z ∈ U) :
    eintegral σ (elog Z) = ((∫ W, Real.log ‖Z - W‖ ∂σ : ℝ) : EReal) := by
  refine Potential.eintegral_eq_integral (H.integrable_log hZ) ?_
  have : ∀ᵐ W ∂σ, W ≠ Z := by
    rw [ae_iff]; simpa using H.singleton hZ
  filter_upwards [this] with W hW
  exact Potential.elog_coe hW.symm

/-- `Q̂ = ℓ + 2 ∫ log |· - W| dσ(W)` on `U`, with `ℓ` real. -/
theorem Near.hatQ_eq (H : Near Q σ D c U) : ∃ l : ℝ, ∀ Z ∈ U,
    hatQ Q σ Z = ((l + 2 * ∫ W, Real.log ‖Z - W‖ ∂σ : ℝ) : EReal) := by
  set e : EReal := eintegral σ Q - 2 * eintegral (σ.prod σ) fun x ↦ elog x.1 x.2 with he
  have key : ∀ Z ∈ U, hatQ Q σ Z = e + ((2 * ∫ W, Real.log ‖Z - W‖ ∂σ : ℝ) : EReal) := by
    intro Z hZ
    rw [hatQ, H.eintegral_elog hZ, EReal.coe_mul]; rfl
  have hne : (ae (area.restrict (D ∩ U))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]; exact H.area_pos.ne'
  obtain ⟨Z, h1, h2⟩ := (H.eq.and (ae_restrict_mem (H.measD.inter H.measurableSet))).exists
  have hQ := H.c2.2.1 Z h2.2
  rw [key Z h2.2] at h1
  have he1 : e ≠ ⊤ := fun h ↦ hQ.1 (by rw [← h1, h, EReal.top_add_coe])
  have he2 : e ≠ ⊥ := fun h ↦ hQ.2 (by rw [← h1, h, EReal.bot_add])
  refine ⟨e.toReal, fun Z hZ ↦ ?_⟩
  rw [key Z hZ, EReal.coe_add, EReal.coe_toReal he1 he2]

theorem Near.hatQ_coe (H : Near Q σ D c U) {Z : ℂ} (hZ : Z ∈ U) :
    hatQ Q σ Z = ((hatQ Q σ Z).toReal : EReal) := by
  obtain ⟨l, hl⟩ := H.hatQ_eq
  rw [hl Z hZ, EReal.toReal_coe]

theorem Near.Q_coe (H : Near Q σ D c U) {Z : ℂ} (hZ : Z ∈ U) :
    Q Z = ((Q Z).toReal : EReal) :=
  (EReal.coe_toReal (H.c2.2.1 Z hZ).1 (H.c2.2.1 Z hZ).2).symm

end AKMW.Limit

end
