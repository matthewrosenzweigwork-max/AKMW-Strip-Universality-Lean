module

public import AKMW.Lib.Examples.DeltoidBoundary
public import AKMW.Lib.Examples.Continuity

/-!
# The logarithmic potential of the deltoid

On the deltoid, `∫ log |z - w| dA(w) = |z|²/2 - Re z³/6 - 3/8` for `dA = dx dy/π`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

/-! ### The potential -/

theorem integral_log_deltoid_of_neg {z : ℂ} (hz : cuspF z < 0) :
    ∫ w in deltoid, Real.log ‖z - w‖ = π * cuspV z := by
  set e : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ) with he
  have he0 : ∀ k, e k ≠ 0 := fun k ↦ by simp only [he]; positivity
  have hzG : ∀ t : ℝ, cuspG (circ t) ≠ z := fun t h ↦ by
    rw [← h, cuspF_cuspG_circle (norm_circ t)] at hz
    exact lt_irrefl _ hz
  set Φ : ℝ → ℝ → ℝ := fun ε t ↦ formP z ε (cuspG (circ t)) * (bdry t).re +
    formM z ε (cuspG (circ t)) * (bdry t).im with hΦ
  have hΦc : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2 := by
    have hw : Continuous fun p : ℝ × ℝ ↦ cuspG (circ p.2) :=
      continuous_cuspG.comp (continuous_circ.comp continuous_snd)
    have hb : Continuous fun p : ℝ × ℝ ↦ bdry p.2 := by
      have : Continuous bdry := by
        unfold bdry
        exact continuous_const.mul (continuous_circ.sub ((continuous_conj.comp continuous_circ).pow 2))
      exact this.comp continuous_snd
    have hn : Continuous fun p : ℝ × ℝ ↦ nq z p.1 (cuspG (circ p.2)) := by
      unfold nq; fun_prop
    have hn0 : ∀ p : ℝ × ℝ, nq z p.1 (cuspG (circ p.2)) ≠ 0 := by
      intro p h
      have h1 : 0 < ‖cuspG (circ p.2) - z‖ ^ 2 :=
        pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hzG p.2))) 2
      rw [Complex.sq_norm, normSq_apply, sub_re, sub_im] at h1
      unfold nq at h
      nlinarith [sq_nonneg p.1]
    have hV : Continuous fun p : ℝ × ℝ ↦ cuspV (cuspG (circ p.2)) := continuous_cuspV.comp hw
    have hl : Continuous fun p : ℝ × ℝ ↦ Real.log (nq z p.1 (cuspG (circ p.2))) / 2 :=
      (hn.log hn0).div_const 2
    have hx : Continuous fun p : ℝ × ℝ ↦ (cuspG (circ p.2)).re := continuous_re.comp hw
    have hy : Continuous fun p : ℝ × ℝ ↦ (cuspG (circ p.2)).im := continuous_im.comp hw
    simp only [hΦ, formP, formM]
    refine Continuous.add (Continuous.mul (Continuous.neg ?_) (continuous_re.comp hb))
      (Continuous.mul ?_ (continuous_im.comp hb))
    · exact (hV.mul ((hy.sub continuous_const).div hn hn0)).sub
        (hl.mul (hy.add (hx.mul hy)))
    · exact (hV.mul ((hx.sub continuous_const).div hn hn0)).sub
        (hl.mul ((hx.sub ((hx.pow 2).div_const 2)).add ((hy.pow 2).div_const 2)))
  have hbd : Tendsto (fun k ↦ ∫ t in (-π)..π, Φ (e k) t) atTop (𝓝 0) := by
    have h1 : Continuous fun ε ↦ ∫ t in (-π)..π, Φ ε t :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := Φ) hΦc _ _
    have h2 := (h1.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h3 : ∫ t in (-π)..π, Φ 0 t = 0 := boundary_eq_zero hz
    rw [h3] at h2
    exact h2
  have hm : MeasurableSet deltoid := isCompact_deltoid.isClosed.measurableSet
  have hsplit : ∀ k, ∫ t in (-π)..π, Φ (e k) t =
      (∫ w in deltoid, cuspV w * (2 * (e k) ^ 2 / nq z (e k) w ^ 2)) -
        ∫ w in deltoid, Real.log (nq z (e k) w) := by
    intro k
    have hn : Continuous (nq z (e k)) := by unfold nq; fun_prop
    have hn0 : ∀ w, nq z (e k) w ≠ 0 := fun w ↦ (nq_pos (he0 k) w).ne'
    simp only [hΦ]
    rw [← green_regularized (he0 k), integral_sub]
    · exact (continuous_cuspV.mul (continuous_const.div (hn.pow 2) fun w ↦
        pow_ne_zero 2 (hn0 w))).continuousOn.integrableOn_compact isCompact_deltoid
    · exact (hn.log hn0).continuousOn.integrableOn_compact isCompact_deltoid
  have h := (tendsto_approx_identity hz).sub (tendsto_log_regularized z)
  have h' := h.congr fun k ↦ (hsplit k).symm
  have := tendsto_nhds_unique h' hbd
  linarith

theorem continuous_integral_log_deltoid :
    Continuous fun z : ℂ ↦ ∫ w in deltoid, Real.log ‖z - w‖ := by
  have : IsFiniteMeasure (volume.restrict deltoid) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_deltoid.measure_lt_top⟩
  refine continuous_integral_log (R := 2) (C := 1) ?_ ?_ integrableOn_log_deltoid
  · exact (ae_restrict_mem isCompact_deltoid.isClosed.measurableSet).mono fun w hw ↦
      mem_closedBall_zero_iff.1 (deltoid_subset hw)
  · rw [one_smul]; exact Measure.restrict_le_self

/-- **The logarithmic potential of the deltoid.** -/
theorem integral_log_deltoid {z : ℂ} (hz : z ∈ deltoid) :
    ∫ w in deltoid, Real.log ‖z - w‖ = π * cuspV z := by
  have h : EqOn (fun z : ℂ ↦ ∫ w in deltoid, Real.log ‖z - w‖) (fun z ↦ π * cuspV z)
      (cuspG '' ball 0 1) := by
    rw [cuspG_image_ball]
    exact fun w hw ↦ integral_log_deltoid_of_neg hw
  refine h.closure continuous_integral_log_deltoid (continuous_const.mul continuous_cuspV) ?_
  rw [deltoid_eq_image] at hz
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
  exact image_closure_subset_closure_image continuous_cuspG hz

end AKMW.Examples

end
