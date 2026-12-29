module

public import AKMW.Lib.Dbar.InPN
public import AKMW.Lib.Limit.Seq
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Two asymptotic statements used in the proof of `lem:approx` (1480, 1534)

`ΔQ ∘ ζ_N → c` uniformly on `B_R`, and `N Q̂(ζ_N(z)) = 2 N log |z| + O_N(1)` at infinity.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ}

/-- `ΔQ ∘ ζ_N → c` uniformly on `B_R` (1480), here on the closed disc. -/
theorem tendstoUniformlyOn_fieldLap_chart (H : SeqData Q σ D p c U n a θ S) (R : ℝ) :
    TendstoUniformlyOn (fun j z ↦ fieldLap Q (chart (a j) (scale c (n j)) (θ j) z)) (fun _ ↦ c)
      atTop (closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hL : ContinuousAt (fieldLap Q) p :=
    (continuousOn_fieldLap H.near.c2).continuousAt (H.near.c2.1.mem_nhds H.mem)
  have hV : {Z | dist (fieldLap Q Z) c < ε} ∈ 𝓝 p := by
    have := Metric.tendsto_nhds.1 hL ε hε
    rwa [H.hc] at this
  filter_upwards [eventually_chart_mem H.near.c_pos H.n_tendsto H.a_tendsto θ hV R] with j hj z hz
  rw [dist_comm]
  exact hj z (mem_closedBall_zero_iff.1 hz)

/-- `N Q̂(ζ_N(z)) = 2 N log |z| + O_N(1)` at infinity (1534). -/
theorem exists_abs_hatQ_chart_sub_le (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ)
    (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    ∃ r C : ℝ, 1 ≤ r ∧ ∀ z : ℂ, r ≤ ‖z‖ →
      |N * (hatQ Q σ (chart a s θ z)).toReal - 2 * N * Real.log ‖z‖| ≤ C := by
  obtain ⟨P, hP, hPQ, -⟩ := Potential.exists_isMinimizer hset
  obtain ⟨R, hR, h⟩ := hP.exists_abs_realHat_sub_le
  set k := Potential.potConst P σ with hk
  set L := |Real.log (s / 2)| + |Real.log (2 * s)| with hL
  refine ⟨max 1 (max (2 * ‖a‖ / s) (4 * R / s)), N * (|k| + 2 + 2 * L), le_max_left _ _,
    fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz2 : 2 * ‖a‖ ≤ s * ‖z‖ := by
    have := (div_le_iff₀ hs).1 ((le_max_left _ _).trans ((le_max_right _ _).trans hz)); linarith
  have hz3 : 4 * R ≤ s * ‖z‖ := by
    have := (div_le_iff₀ hs).1 ((le_max_right _ _).trans ((le_max_right _ _).trans hz)); linarith
  have hz0 : 0 < ‖z‖ := by linarith
  set Z := chart a s θ z with hZ
  have h1 : ‖(s : ℂ) * exp (θ * I) * z‖ = s * ‖z‖ := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le, Limit.norm_exp_mul_I, mul_one]
  have h2 : s / 2 * ‖z‖ ≤ ‖Z‖ := by
    have := norm_sub_le_norm_add a ((s : ℂ) * exp (θ * I) * z)
    have h3 := norm_sub_norm_le ((s : ℂ) * exp (θ * I) * z) (-a)
    rw [norm_neg, sub_neg_eq_add, h1, add_comm _ a] at h3
    rw [hZ, chart]; linarith
  have h3 : ‖Z‖ ≤ 2 * s * ‖z‖ := by
    have := norm_add_le a ((s : ℂ) * exp (θ * I) * z)
    rw [h1] at this
    rw [hZ, chart]; linarith
  have hZ0 : 0 < ‖Z‖ := lt_of_lt_of_le (by positivity) h2
  have h4 := h Z (by linarith)
  have h5 : 4 * R / ‖Z‖ ≤ 2 := by rw [div_le_iff₀ hZ0]; linarith
  have h6 : |Real.log ‖Z‖ - Real.log ‖z‖| ≤ L := by
    have h7 := Real.log_le_log (by positivity) h2
    have h8 := Real.log_le_log hZ0 h3
    rw [Real.log_mul (by positivity) hz0.ne'] at h7 h8
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (s / 2)), abs_nonneg (Real.log (2 * s))]
    · linarith [le_abs_self (Real.log (2 * s)), abs_nonneg (Real.log (s / 2))]
  rw [← hPQ, hP.toReal_hatQ, show N * Potential.realHat P σ Z - 2 * N * Real.log ‖z‖ =
    N * (Potential.realHat P σ Z - 2 * Real.log ‖z‖) by ring, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  have h9 := abs_le.1 (h4.trans h5)
  have h10 := abs_le.1 h6
  rw [abs_le]
  constructor
  · linarith [neg_abs_le k]
  · linarith [le_abs_self k]

end AKMW.Dbar

end
