module

public import AKMW.Lib.Growth.Region
public import AKMW.Lib.Limit.Chart
public import AKMW.Lib.Limit.Field
public import AKMW.Lib.Limit.WeakLap
public import AKMW.Defs.DirichletEstimate
public import AKMW.Defs.VNTruncated
public import AKMW.Defs.RhoN
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.Topology.MetricSpace.Lipschitz.CompactSupport
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The truncated logarithm is Lipschitz with compact support (paper 1112-1147)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

/-- `C₀⁻¹ s |P(Z)| e^{-N hatQ(Z)/2}`, the function under the truncated logarithm (1114-1117). -/
@[expose] noncomputable def amp (Q : ℂ → EReal) (σ : Measure ℂ) (C₀ : ℝ) (N : ℕ) (s : ℝ) (P : Polynomial ℂ)
    (Z : ℂ) : ℝ :=
  C₀⁻¹ * s * ‖P.eval Z‖ * Real.exp (-(N * (hatQ Q σ Z).toReal) / 2)

/-- What is known after the collar estimate (1121-1141): the function is at most `1` on `G \ E`,
where `G` is a neighborhood of `E`. -/
structure Cut (Q : ℂ → EReal) (σ : Measure ℂ) (E G : Set ℂ) (C₀ : ℝ) (N : ℕ) (s : ℝ)
    (P : Polynomial ℂ) : Prop where
  isOpen : IsOpen G
  sub : E ⊆ G
  le : ∀ Z ∈ G \ E, amp Q σ C₀ N s P Z ≤ 1

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E G U : Set ℂ} {M c C₀ s θ : ℝ} {N : ℕ} {a : ℂ}
  {P : Polynomial ℂ}

theorem amp_nonneg (hC₀ : 0 < C₀) (hs : 0 < s) (Z : ℂ) : 0 ≤ amp Q σ C₀ N s P Z := by
  unfold amp; positivity

theorem vN_of_mem {z : ℂ} (hz : chart a s θ z ∈ E) : vN Q σ E C₀ N a s θ P z = 0 :=
  indicator_of_notMem (s := (rescaledSet E a s θ)ᶜ) (fun h ↦ h hz) _

theorem vN_of_notMem {z : ℂ} (hz : chart a s θ z ∉ E) :
    vN Q σ E C₀ N a s θ P z = Real.posLog (amp Q σ C₀ N s P (chart a s θ z)) :=
  indicator_of_mem (s := (rescaledSet E a s θ)ᶜ) hz _

theorem vN_eq_zero (hC₀ : 0 < C₀) (hs : 0 < s) {z : ℂ}
    (h : chart a s θ z ∉ E → amp Q σ C₀ N s P (chart a s θ z) ≤ 1) :
    vN Q σ E C₀ N a s θ P z = 0 := by
  by_cases hz : chart a s θ z ∈ E
  · exact vN_of_mem hz
  · rw [vN_of_notMem hz, Real.posLog_eq_zero_iff, abs_of_nonneg (amp_nonneg hC₀ hs _)]
    exact h hz

theorem vN_nonneg (z : ℂ) : 0 ≤ vN Q σ E C₀ N a s θ P z :=
  indicator_nonneg (fun _ _ ↦ Real.posLog_nonneg) z

/-- The open set where `v_N = max (w_N, 0)` with `w_N` of class `C¹`. -/
@[expose] def good (E : Set ℂ) (a : ℂ) (s θ : ℝ) (P : Polynomial ℂ) : Set ℂ :=
  {z | chart a s θ z ∉ E ∧ P.eval (chart a s θ z) ≠ 0}

/-- `w_N = log (C₀⁻¹ s |P ∘ ζ_N|) - (N/2) hatQ ∘ ζ_N`. -/
@[expose] noncomputable def wN (Q : ℂ → EReal) (σ : Measure ℂ) (C₀ : ℝ) (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Polynomial ℂ)
    (z : ℂ) : ℝ :=
  Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖) - N / 2 * (hatQ Q σ (chart a s θ z)).toReal

theorem isOpen_good (hE : IsClosed E) : IsOpen (good E a s θ P) :=
  (hE.isOpen_compl.preimage (continuous_chart a s θ)).inter
    (isOpen_ne.preimage ((Polynomial.continuous P).comp (continuous_chart a s θ)))

theorem contDiff_chart (n : ℕ∞ω) : ContDiff ℝ n (chart a s θ) := by
  unfold chart; fun_prop

theorem contDiffOn_wN (H : Region Q σ D E U M) (hC₀ : 0 < C₀) (hs : 0 < s) :
    ContDiffOn ℝ 1 (wN Q σ C₀ N a s θ P) (good E a s θ P) := by
  unfold wN
  have h1 : ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ (chart a s θ z)).toReal) (good E a s θ P) :=
    H.smooth.comp (contDiff_chart 1).contDiffOn fun z hz ↦ hz.1
  have h2 : ContDiff ℝ 1 fun z ↦ P.eval (chart a s θ z) :=
    (P.contDiff_aeval (𝕜 := ℂ) 1 |>.restrict_scalars ℝ).comp (contDiff_chart 1)
  refine ContDiffOn.sub (ContDiffOn.log (contDiffOn_const.mul
    (h2.contDiffOn.norm ℝ fun z hz ↦ hz.2)) fun z hz ↦ ?_) (contDiffOn_const.mul h1)
  have := norm_pos_iff.2 hz.2
  positivity

theorem vN_eq_max (hC₀ : 0 < C₀) (hs : 0 < s) {z : ℂ} (hz : z ∈ good E a s θ P) :
    vN Q σ E C₀ N a s θ P z = max (wN Q σ C₀ N a s θ P z) 0 := by
  have h1 := norm_pos_iff.2 hz.2
  rw [vN_of_notMem hz.1, Real.posLog_apply, max_comm, amp, wN,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  congr 1; ring

theorem continuousOn_amp (H : Region Q σ D E U M) : ContinuousOn (amp Q σ C₀ N s P) Eᶜ := by
  unfold amp
  exact (continuous_const.mul (Polynomial.continuous P).norm).continuousOn.mul
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul H.smooth.continuousOn).neg.div_const 2))

/-- `v_N` vanishes near the removed set and near every zero of `P ∘ ζ_N` (1145). -/
theorem vN_eventually_zero (H : Region Q σ D E U M) (hG : Cut Q σ E G C₀ N s P) (hC₀ : 0 < C₀)
    (hs : 0 < s) {z : ℂ} (hz : z ∉ good E a s θ P) :
    ∀ᶠ w in 𝓝 z, vN Q σ E C₀ N a s θ P w = 0 := by
  by_cases hE : chart a s θ z ∈ E
  · have h1 : ∀ᶠ w in 𝓝 z, chart a s θ w ∈ G :=
      (continuous_chart a s θ).continuousAt (hG.isOpen.mem_nhds (hG.sub hE))
    filter_upwards [h1] with w hw
    exact vN_eq_zero hC₀ hs fun h ↦ hG.le _ ⟨hw, h⟩
  · have hP : P.eval (chart a s θ z) = 0 := by
      by_contra hcon; exact hz ⟨hE, hcon⟩
    have h1 : ContinuousAt (fun w ↦ amp Q σ C₀ N s P (chart a s θ w)) z :=
      ((continuousOn_amp H).continuousAt (H.isClosed.isOpen_compl.mem_nhds hE)).comp
        (continuous_chart a s θ).continuousAt
    have h2 : amp Q σ C₀ N s P (chart a s θ z) < 1 := by simp [amp, hP]
    filter_upwards [h1.eventually (gt_mem_nhds h2)] with w hw
    exact vN_eq_zero hC₀ hs fun _ ↦ hw.le

theorem tsupport_vN_subset (H : Region Q σ D E U M) (hG : Cut Q σ E G C₀ N s P) (hC₀ : 0 < C₀)
    (hs : 0 < s) : tsupport (vN Q σ E C₀ N a s θ P) ⊆ good E a s θ P := by
  intro z hz
  by_contra hcon
  exact (notMem_tsupport_iff_eventuallyEq.2 (vN_eventually_zero H hG hC₀ hs hcon)) hz

/-- (1144-1146): `v_N` is locally Lipschitz. -/
theorem locallyLipschitz_vN (H : Region Q σ D E U M) (hG : Cut Q σ E G C₀ N s P) (hC₀ : 0 < C₀)
    (hs : 0 < s) : LocallyLipschitz (vN Q σ E C₀ N a s θ P) := by
  intro z
  by_cases hz : z ∈ good E a s θ P
  · have hO := (isOpen_good (a := a) (s := s) (θ := θ) (P := P) H.isClosed).mem_nhds hz
    obtain ⟨K, t, ht, hK⟩ :=
      ((contDiffOn_wN (N := N) H hC₀ hs).contDiffAt hO).exists_lipschitzOnWith
    refine ⟨K, t ∩ good E a s θ P, inter_mem ht hO, LipschitzOnWith.of_dist_le_mul
      fun x hx y hy ↦ ?_⟩
    rw [vN_eq_max hC₀ hs hx.2, vN_eq_max hC₀ hs hy.2, Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.dist_eq]
    exact hK.dist_le_mul x hx.1 y hy.1
  · refine ⟨0, _, vN_eventually_zero H hG hC₀ hs hz, LipschitzOnWith.of_dist_le_mul
      fun x hx y hy ↦ ?_⟩
    rw [show vN Q σ E C₀ N a s θ P x = 0 from hx, show vN Q σ E C₀ N a s θ P y = 0 from hy]
    simp

/-- (1146-1148): the degree constraint gives `|P(Z)| e^{-N hatQ(Z)/2} = O(|Z|⁻¹)`. -/
theorem exists_amp_le (H : Region Q σ D E U M) (hC₀ : 0 < C₀) (hs : 0 < s) (hP : P.degree < N) :
    ∃ A R : ℝ, 0 ≤ A ∧ 1 ≤ R ∧ ∀ Z, R ≤ ‖Z‖ → amp Q σ C₀ N s P Z ≤ A / ‖Z‖ := by
  obtain ⟨R, B, hR, hb⟩ := H.infinity
  rcases eq_or_ne P 0 with rfl | hP0
  · exact ⟨0, R, le_rfl, hR, fun Z _ ↦ by simp [amp]⟩
  have hd : P.natDegree < N := (Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP
  set A₀ : ℝ := ∑ i ∈ Finset.range N, ‖P.coeff i‖ with hA₀
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C₀⁻¹ * s * (A₀ * Real.exp (N * B / 2)), R, by positivity, hR, fun Z hZ ↦ ?_⟩
  have hZ1 : 1 ≤ ‖Z‖ := hR.trans hZ
  have hZ0 : 0 < ‖Z‖ := by linarith
  have h1 : ‖P.eval Z‖ * ‖Z‖ ≤ A₀ * ‖Z‖ ^ N := by
    rw [Polynomial.eval_eq_sum_range' hd, hA₀, Finset.sum_mul]
    calc ‖∑ i ∈ Finset.range N, P.coeff i * Z ^ i‖ * ‖Z‖
        ≤ (∑ i ∈ Finset.range N, ‖P.coeff i * Z ^ i‖) * ‖Z‖ := by gcongr; exact norm_sum_le _ _
      _ = ∑ i ∈ Finset.range N, ‖P.coeff i‖ * ‖Z‖ ^ (i + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow, pow_succ, mul_assoc]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          gcongr
          exact Finset.mem_range.1 hi
  have h2 : Real.exp (-(N * (hatQ Q σ Z).toReal) / 2) ≤ Real.exp (N * B / 2) / ‖Z‖ ^ N := by
    have h3 : -(N * (hatQ Q σ Z).toReal) / 2 ≤ N * B / 2 - N * Real.log ‖Z‖ := by
      have := mul_le_mul_of_nonneg_left (hb Z hZ) (Nat.cast_nonneg (α := ℝ) N)
      linarith
    refine (Real.exp_le_exp.2 h3).trans (le_of_eq ?_)
    rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hZ0]
  have h4 : ‖P.eval Z‖ ≤ A₀ * ‖Z‖ ^ N / ‖Z‖ := (le_div_iff₀ hZ0).2 h1
  calc amp Q σ C₀ N s P Z
      ≤ C₀⁻¹ * s * (A₀ * ‖Z‖ ^ N / ‖Z‖) * (Real.exp (N * B / 2) / ‖Z‖ ^ N) := by
        unfold amp; gcongr
    _ = C₀⁻¹ * s * (A₀ * Real.exp (N * B / 2)) / ‖Z‖ := by field_simp

/-- (1146-1148): `v_N` has compact support. -/
theorem hasCompactSupport_vN (H : Region Q σ D E U M) (hC₀ : 0 < C₀) (hs : 0 < s)
    (hP : P.degree < N) : HasCompactSupport (vN Q σ E C₀ N a s θ P) := by
  obtain ⟨A, R, hA, hR, hb⟩ := exists_amp_le H hC₀ hs hP
  have hK : IsCompact (chart a s θ ⁻¹' closedBall 0 (max R A)) :=
    (chartHomeo a hs.ne' θ).isCompact_preimage.2 (isCompact_closedBall _ _)
  refine HasCompactSupport.intro hK fun z hz ↦ vN_eq_zero hC₀ hs fun _ ↦ ?_
  have h1 : max R A < ‖chart a s θ z‖ := by simpa using hz
  have h2 : 0 < ‖chart a s θ z‖ := by linarith [le_max_left R A]
  refine (hb _ ((le_max_left _ _).trans h1.le)).trans ?_
  rw [div_le_one h2]
  exact (le_max_right _ _).trans h1.le

end AKMW.Growth

end
