module

public import AKMW.Lib.Growth.VNLaplacian
public import AKMW.Lib.Potential.Submean
public import AKMW.Lib.Potential.Weights
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The two submean inequalities in microscopic coordinates (used for paper 1158-1165)

`log (k |P ∘ ζ_N|)` and `hatQ ∘ ζ_N` are at most their averages over discs. For the first, `P` is a
product of linear factors and the inequality for `log |· - b|` is used for each root `b`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s θ r k : ℝ} {a b z₀ : ℂ}
  {P : Polynomial ℂ}

theorem volume_real_ball (c : ℂ) {t : ℝ} (ht : 0 < t) :
    volume.real (ball c t) = Real.pi * t ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ht.le]
  simp [mul_comm]

/-- One linear factor. -/
theorem log_chart_submean (hs : 0 < s) (hb : chart a s θ z₀ ≠ b) (hr : 0 < r) :
    IntegrableOn (fun y ↦ Real.log ‖chart a s θ y - b‖) (ball z₀ r) ∧
      volume.real (ball z₀ r) * Real.log ‖chart a s θ z₀ - b‖ ≤
        ∫ y in ball z₀ r, Real.log ‖chart a s θ y - b‖ := by
  set x := (chartHomeo a hs.ne' θ).symm b with hx
  have hxb : chart a s θ x = b := (chartHomeo a hs.ne' θ).apply_symm_apply b
  have hval : ∀ y, y ≠ x → Real.log ‖chart a s θ y - b‖ = Real.log s + Real.log ‖x - y‖ := by
    intro y hy
    rw [← hxb, norm_chart_sub a hs.le, norm_sub_rev,
      Real.log_mul hs.ne' (norm_pos_iff.2 (sub_ne_zero.2 hy.symm)).ne']
  have hx0 : x ≠ z₀ := fun h ↦ hb (h ▸ hxb)
  have hae : ∀ᵐ y ∂(volume : Measure ℂ).restrict (ball z₀ r),
      Real.log s + Real.log ‖x - y‖ = Real.log ‖chart a s θ y - b‖ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) x)] with y hy
    exact (hval y hy).symm
  have hi : IntegrableOn (fun y ↦ Real.log ‖x - y‖) (ball z₀ r) :=
    ((TauCeti.locallyIntegrable_log_norm_sub (μ := volume) x).integrableOn_isCompact
      (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
  have hci : IntegrableOn (fun _ : ℂ ↦ Real.log s) (ball z₀ r) :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨(hci.add hi).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add hci hi, setIntegral_const, smul_eq_mul,
    hval z₀ hx0.symm, mul_add]
  exact add_le_add le_rfl (Potential.log_mul_le_setIntegral_ball hx0 hr)

/-- A product of linear factors, as a sum of logarithms. -/
theorem sum_log_chart_submean (hs : 0 < s) (hr : 0 < r) (m : Multiset ℂ)
    (hm : ∀ b ∈ m, chart a s θ z₀ ≠ b) :
    IntegrableOn (fun y ↦ (m.map fun b ↦ Real.log ‖chart a s θ y - b‖).sum) (ball z₀ r) ∧
      volume.real (ball z₀ r) * (m.map fun b ↦ Real.log ‖chart a s θ z₀ - b‖).sum ≤
        ∫ y in ball z₀ r, (m.map fun b ↦ Real.log ‖chart a s θ y - b‖).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    obtain ⟨h1, h2⟩ := ih fun b' hb' ↦ hm b' (Multiset.mem_cons_of_mem hb')
    obtain ⟨h3, h4⟩ := log_chart_submean hs (hm b (Multiset.mem_cons_self b m)) hr
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨h3.add h1, ?_⟩
    rw [integral_add h3 h1, mul_add]
    exact add_le_add h4 h2

theorem log_norm_prod_sub (w : ℂ) (m : Multiset ℂ) (hm : ∀ b ∈ m, w ≠ b) :
    (m.map fun b ↦ w - b).prod ≠ 0 ∧ Real.log ‖(m.map fun b ↦ w - b).prod‖ =
      (m.map fun b ↦ Real.log ‖w - b‖).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    obtain ⟨h1, h2⟩ := ih fun b' hb' ↦ hm b' (Multiset.mem_cons_of_mem hb')
    have h3 : w - b ≠ 0 := sub_ne_zero.2 (hm b (Multiset.mem_cons_self b m))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero h3 h1, ?_⟩
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h3) (norm_ne_zero_iff.2 h1), h2]

/-- The zeros of `P ∘ ζ` are a null set. -/
theorem ae_eval_chart_ne_zero (hs : 0 < s) (hP : P ≠ 0) :
    ∀ᵐ y ∂(volume : Measure ℂ), P.eval (chart a s θ y) ≠ 0 := by
  have h1 : {y : ℂ | P.eval (chart a s θ y) = 0}.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hP).preimage
      (chartHomeo a hs.ne' θ).injective.injOn).subset fun y hy ↦ hy
  exact measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero volume)

/-- `log (k |P ∘ ζ|)` is at most its average over a disc centered off the zeros. -/
theorem log_eval_submean (hs : 0 < s) (hk : 0 < k) (hr : 0 < r)
    (hP : P.eval (chart a s θ z₀) ≠ 0) :
    IntegrableOn (fun y ↦ Real.log (k * ‖P.eval (chart a s θ y)‖)) (ball z₀ r) ∧
      volume.real (ball z₀ r) * Real.log (k * ‖P.eval (chart a s θ z₀)‖) ≤
        ∫ y in ball z₀ r, Real.log (k * ‖P.eval (chart a s θ y)‖) := by
  have hP0 : P ≠ 0 := fun h ↦ hP (by rw [h, Polynomial.eval_zero])
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  set K := Real.log k + Real.log ‖P.leadingCoeff‖ with hK
  have hval : ∀ w, P.eval w ≠ 0 → Real.log (k * ‖P.eval w‖) =
      K + (P.roots.map fun b ↦ Real.log ‖w - b‖).sum := by
    intro w hw
    have h1 : ∀ b ∈ P.roots, w ≠ b := fun b hb h ↦
      hw (h ▸ (Polynomial.mem_roots hP0).1 hb)
    obtain ⟨h2, h3⟩ := log_norm_prod_sub w P.roots h1
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul,
      Real.log_mul hk.ne' (mul_ne_zero (norm_ne_zero_iff.2 hl) (norm_ne_zero_iff.2 h2)),
      Real.log_mul (norm_ne_zero_iff.2 hl) (norm_ne_zero_iff.2 h2), h3, hK, add_assoc]
  have hae : ∀ᵐ y ∂(volume : Measure ℂ).restrict (ball z₀ r),
      K + (P.roots.map fun b ↦ Real.log ‖chart a s θ y - b‖).sum =
        Real.log (k * ‖P.eval (chart a s θ y)‖) :=
    ae_restrict_of_ae ((ae_eval_chart_ne_zero hs hP0).mono fun y hy ↦ (hval _ hy).symm)
  obtain ⟨h1, h2⟩ := sum_log_chart_submean (a := a) (θ := θ) (z₀ := z₀) hs hr P.roots
    fun b hb h ↦ hP (h ▸ (Polynomial.mem_roots hP0).1 hb)
  have hci : IntegrableOn (fun _ : ℂ ↦ K) (ball z₀ r) := integrableOn_const measure_ball_lt_top.ne
  refine ⟨(hci.add h1).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add hci h1, setIntegral_const, smul_eq_mul, hval _ hP,
    mul_add]
  exact add_le_add le_rfl h2

/-- `hatQ ∘ ζ` is at most its average over every disc. -/
theorem hatQ_chart_submean (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hs : 0 < s)
    (hr : 0 < r) :
    volume.real (ball z₀ r) * (hatQ Q σ (chart a s θ z₀)).toReal ≤
      ∫ y in ball z₀ r, (hatQ Q σ (chart a s θ y)).toReal := by
  obtain ⟨V, hV, hVQ, -⟩ := Potential.exists_isMinimizer hset
  have h1 := hV.submean (chart a s θ z₀) (mul_pos hs hr)
  simp only [← hV.toReal_hatQ, hVQ] at h1
  have hmem : ∀ y, chart a s θ y ∈ ball (chart a s θ z₀) (s * r) ↔ y ∈ ball z₀ r := fun y ↦ by
    rw [mem_ball_iff_norm, mem_ball_iff_norm, norm_chart_sub a hs.le, mul_lt_mul_iff_right₀ hs]
  have h2 : ∫ Z in ball (chart a s θ z₀) (s * r), (hatQ Q σ Z).toReal =
      s ^ 2 * ∫ y in ball z₀ r, (hatQ Q σ (chart a s θ y)).toReal := by
    rw [← integral_indicator measurableSet_ball, ← integral_chart (a := a) (θ := θ) hs.ne',
      ← integral_indicator measurableSet_ball]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball z₀ r
    · simp only
      rw [indicator_of_mem hy, indicator_of_mem ((hmem y).2 hy)]
    · simp only
      rw [indicator_of_notMem hy, indicator_of_notMem (mt (hmem y).1 hy)]
  rw [h2, volume_real_ball _ (mul_pos hs hr)] at h1
  rw [volume_real_ball _ hr]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) (by positivity : 0 < s ^ 2)
  ring

end AKMW.Growth

end
