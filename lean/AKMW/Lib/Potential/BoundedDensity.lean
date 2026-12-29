module

public import AKMW.Lib.Potential.Circle
public import AKMW.Lib.Potential.Submean
public import AKMW.Lib.Potential.EnergyParts
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Bounded density of the minimizer where `Q` is `C²` (paper 918-932)

`σ(B_r(z)) ≤ C r²` for `z` near a point where `Q` is `C²`; hence `σ` has a bounded density there.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ} {U : Set ℂ}

/-- The second order Taylor bound of a `C²` function, uniformly near a point. -/
theorem exists_taylor_bound {q : ℂ → ℝ} (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U) {p : ℂ}
    (hp : p ∈ U) : ∃ δ : ℝ, 0 < δ ∧ ball p δ ⊆ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ z₀ ∈ ball p (δ / 2), ∀ z, ‖z - z₀‖ < δ / 2 →
        q z ≤ q z₀ + fderiv ℝ q z₀ (z - z₀) + K * ‖z - z₀‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 2 q p := hq.contDiffAt (hU.mem_nhds hp)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ q) p := h1.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h2.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hU.mem_nhds hp))
  refine ⟨δ, hδ, fun z hz ↦ (hsub hz).2, K, K.2, fun z₀ hz₀ z hz ↦ ?_⟩
  have hin : ∀ x, ‖x - z₀‖ < δ / 2 → x ∈ ball p δ := fun x hx ↦ by
    rw [mem_ball] at hz₀ ⊢
    rw [← dist_eq_norm] at hx
    linarith [dist_triangle x z₀ p]
  have hconv : Convex ℝ (closedBall z₀ ‖z - z₀‖) := convex_closedBall _ _
  have hin' : ∀ x ∈ closedBall z₀ ‖z - z₀‖, x ∈ ball p δ := fun x hx ↦
    hin x (by rw [← dist_eq_norm]; exact (mem_closedBall.1 hx).trans_lt hz)
  have h3 := hconv.norm_image_sub_le_of_norm_fderiv_le' (f := q) (φ := fderiv ℝ q z₀)
    (C := K * ‖z - z₀‖) (x := z₀) (y := z)
    (fun x hx ↦ (hq.contDiffAt (hU.mem_nhds (hsub (hin' x hx)).2)).differentiableAt (by norm_num))
    (fun x hx ↦ by
      rw [← dist_eq_norm]
      refine (hK.dist_le_mul x (hsub (hin' x hx)).1 z₀
        (hsub (hin' z₀ (mem_closedBall_self (norm_nonneg _)))).1).trans ?_
      exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) K.2)
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have h4 := (le_abs_self _).trans h3
  nlinarith [h4]

/-- The circle average of an affine function is its value at the center. -/
theorem circleAverage_affine (L : ℂ →L[ℝ] ℝ) (a : ℝ) (c : ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ a + L (z - c)) c r = a := by
  have h1 : Real.circleAverage (fun z : ℂ ↦ z - c) c r = c - c :=
    circleAverage_of_differentiable_on_off_countable countable_empty (by fun_prop)
      fun z _ ↦ (differentiableAt_id.sub_const c)
  have hci : CircleIntegrable (fun z : ℂ ↦ z - c) c r :=
    (continuous_id.sub continuous_const).continuousOn.circleIntegrable'
  have h2 := L.circleAverage_comp_comm hci
  have h3 : CircleIntegrable (fun z ↦ L (z - c)) c r :=
    (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn.circleIntegrable'
  rw [Real.circleAverage_fun_add (circleIntegrable_const a c r) h3, Real.circleAverage_const]
  have h4 : Real.circleAverage (fun z ↦ L (z - c)) c r = L (c - c) := by
    rw [← h1]; exact h2
  rw [h4, sub_self, map_zero, add_zero]

/-- The mass of small balls centered on the support, near a point where `Q` is `C²` (918-925). -/
theorem IsMinimizer.exists_ball_le (h : IsMinimizer Q σ) (hC : IsC2On Q U) {p : ℂ} (hp : p ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z₀ ∈ ball p δ, z₀ ∈ σ.support → ∀ r, 0 < r → r < δ →
      σ.real (closedBall z₀ r) ≤ K * r ^ 2 := by
  obtain ⟨δ, hδ, hsub, K, hK, hT⟩ := exists_taylor_bound hC.1 hC.2.2 hp
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨δ / 4, by positivity, 4 * K / (2 * Real.log 2), by positivity,
    fun z₀ hz₀ hs r hr hrδ ↦ ?_⟩
  have husc : ∀ z ∈ ball p δ, UpperSemicontinuousAt Q z := fun z hz ↦
    ((IsC2On.continuousOn hC).continuousAt (hC.1.mem_nhds (hsub hz))).upperSemicontinuousAt
  have hz₀' : z₀ ∈ ball p (δ / 2) := ball_subset_ball (by linarith) hz₀
  have hz₀'' : z₀ ∈ ball p δ := ball_subset_ball (by linarith) hz₀
  have h1 : realHat Q σ z₀ = (Q z₀).toReal := by
    rw [← h.hatQ_eq_of_mem (husc z₀ hz₀'') hs, h.toReal_hatQ]
  have h2 := h.jensen z₀ hr
  have h3 : Real.circleAverage (realHat Q σ) z₀ (2 * r) ≤ Real.circleAverage
      (fun z ↦ ((Q z₀).toReal + K * (2 * r) ^ 2) +
        fderiv ℝ (fun z ↦ (Q z).toReal) z₀ (z - z₀)) z₀ (2 * r) := by
    refine Real.circleAverage_mono (h.circleIntegrable z₀ (by positivity)) ?_ fun z hz ↦ ?_
    · refine ContinuousOn.circleIntegrable' (Continuous.continuousOn ?_)
      fun_prop
    · rw [abs_of_pos (by positivity), mem_sphere, dist_eq_norm] at hz
      have h4 : z ∈ ball p δ := by
        rw [mem_ball] at hz₀ ⊢
        have h5 := dist_triangle z z₀ p
        rw [dist_eq_norm z z₀, hz] at h5
        linarith
      have h6 := hT z₀ hz₀' z (by rw [hz]; linarith)
      have h7 : realHat Q σ z ≤ (Q z).toReal := by
        have h8 := h.hatQ_le (husc z h4)
        rwa [h.hatQ_eq, ← IsC2On.coe_toReal hC (hsub h4), EReal.coe_le_coe_iff] at h8
      rw [hz] at h6
      linarith
  rw [circleAverage_affine] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Near a point where `Q` is `C²` the minimizer has bounded density (930-932). -/
theorem IsMinimizer.exists_restrict_ball_le (h : IsMinimizer Q σ) (hC : IsC2On Q U) {p : ℂ}
    (hp : p ∈ U) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ≥0, σ.restrict (ball p ρ) ≤ C • volume := by
  have := h.prob
  obtain ⟨δ, hδ, K, hK, hb⟩ := h.exists_ball_le hC hp
  set C : ℝ≥0 := (4 * K / Real.pi).toNNReal with hCdef
  refine ⟨δ / 2, by positivity, C, ?_⟩
  have key : ∀ z ∈ ball p (δ / 2), ∀ r, 0 < r → r < δ / 2 →
      σ (closedBall z r) ≤ (C • (volume : Measure ℂ)) (closedBall z r) := by
    intro z hz r hr hrδ
    rcases (closedBall z r ∩ σ.support).eq_empty_or_nonempty with he | ⟨w, hw, hws⟩
    · have h1 : σ (closedBall z r) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) (Measure.measure_compl_support (μ := σ))
        exact fun hxs ↦ (he.subset ⟨hx, hxs⟩ : x ∈ (∅ : Set ℂ))
      rw [h1]; exact zero_le
    · have h1 : w ∈ ball p δ := by
        rw [mem_ball] at hz ⊢
        rw [mem_closedBall] at hw
        linarith [dist_triangle w z p]
      have h2 : closedBall z r ⊆ closedBall w (2 * r) := by
        refine closedBall_subset_closedBall' ?_
        rw [mem_closedBall, dist_comm] at hw
        linarith
      have h3 := hb w h1 hws (2 * r) (by positivity) (by linarith)
      have h4 : σ (closedBall w (2 * r)) ≤ ENNReal.ofReal (K * (2 * r) ^ 2) := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal h3
      refine (measure_mono h2).trans (h4.trans ?_)
      have hpi := Real.pi_pos
      rw [smul_apply, Complex.volume_closedBall, ENNReal.smul_def, smul_eq_mul, hCdef,
        ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi),
        ← ENNReal.ofReal_mul (by positivity)]
      change _ ≤ ENNReal.ofReal _ * _
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [NNReal.coe_real_pi]
      field_simp
      ring
  have h5 : ∀ s ⊆ ball p (δ / 2), σ s ≤ (C • (volume : Measure ℂ)) s := by
    intro s hs
    refine (Besicovitch.vitaliFamily (σ + volume)).measure_le_of_frequently_le (C • volume)
      (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)) s fun x hx ↦ ?_
    refine (Besicovitch.tendsto_filterAt (σ + volume) x).frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by positivity)] with r hr
    exact key x (hs hx) r hr.1 hr.2
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.restrict_apply hs]
  exact (h5 _ inter_subset_right).trans (measure_mono inter_subset_left)

/-- On compact subsets of a region where `Q` is `C²` the minimizer has bounded density. -/
theorem IsMinimizer.exists_restrict_le (h : IsMinimizer Q σ) (hC : IsC2On Q U) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ C : ℝ≥0, σ.restrict K ≤ C • volume := by
  refine hK.induction_on (p := fun s ↦ ∃ C : ℝ≥0, σ.restrict s ≤ C • volume) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro s t hst ⟨C, hC⟩
    exact ⟨C, (Measure.restrict_mono hst le_rfl).trans hC⟩
  · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', (Measure.restrict_union_le s t).trans ?_⟩
    rw [add_smul]
    exact add_le_add hC hC'
  · intro x hx
    obtain ⟨ρ, hρ, C, hC⟩ := h.exists_restrict_ball_le hC (hKU hx)
    exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ), C, hC⟩

end AKMW.Potential

end
