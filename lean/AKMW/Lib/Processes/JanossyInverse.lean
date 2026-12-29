module

public import AKMW.Lib.Processes.Janossy
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Correlation densities in terms of Janossy densities (paper 1678-1685)

For densities bounded by `C^k` almost everywhere on `E^k`,
`∑_l 1/l! ∫_{E^l} j_{k+l}(z, w) dw = ρ_k(z)` for almost every `z ∈ E^k`: the series for `j_{k+l}`
is substituted, and the double series is absolutely convergent and is summed along `l + m = n`
by the binomial formula. For `k = 0` this is the normalization `∑_l 1/l! ∫_{E^l} j_l = 1`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

public section

namespace AKMW.Processes

variable {ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E : Set ℂ} {C : ℝ}

/-- Reindexing along an equality of lengths does not change the value. -/
theorem apply_comp_cast (f : ∀ k : ℕ, (Fin k → ℂ) → ℝ) {m n : ℕ} (h : n = m) (z : Fin m → ℂ) :
    f n (z ∘ Fin.cast h) = f m z := by
  subst h; rfl

theorem sum_antidiagonal_alternating (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, ((p.1.factorial : ℝ)⁻¹ * ((-1) ^ p.2 / p.2.factorial)) =
      if n = 0 then 1 else 0 := by
  have h1 := (Commute.all (1 : ℝ) (-1)).add_pow' n
  rw [add_neg_cancel] at h1
  have h2 : ∑ p ∈ Finset.antidiagonal n, ((p.1.factorial : ℝ)⁻¹ * ((-1) ^ p.2 / p.2.factorial)) =
      (n.factorial : ℝ)⁻¹ * 0 ^ n := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨l, m⟩ := p
    rw [Finset.mem_antidiagonal] at hp
    simp only at hp ⊢
    subst hp
    have h3 : (((l + m).choose l : ℕ) : ℝ) * l.factorial * m.factorial = (l + m).factorial := by
      have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l m)
      rw [Nat.add_sub_cancel_left] at h4
      exact_mod_cast h4
    have hl : (l.factorial : ℝ) ≠ 0 := by positivity
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hn : ((l + m).factorial : ℝ) ≠ 0 := by positivity
    rw [one_pow, one_mul, nsmul_eq_mul]
    field_simp
    rw [← h3]; ring
  rw [h2]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

variable [IsFiniteMeasure (area.restrict E)]

/-- Source 1678-1685: `∑_l 1/l! ∫_{E^l} j_{k+l}(z, w) dw = ρ_k(z)` for almost every
`z ∈ E^k`. -/
theorem WindowBound.hasSum_integral_janossy_append (h : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, HasSum (fun l : ℕ ↦ (l.factorial : ℝ)⁻¹ *
      ∫ w, janossy ρ E (k + l) (Fin.append z w) ∂windowMeasure E l) (ρ k z) := by
  set a := area.real E with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hC := h.nonneg
  have h1 : ∀ᵐ z ∂windowMeasure E k, ∀ l, ∀ᵐ w ∂windowMeasure E l, ∀ m,
      |janossyTerm ρ E (k + l) m (Fin.append z w)| ≤ C ^ (k + l) * ((C * a) ^ m / m.factorial) :=
    ae_all_iff.2 fun l ↦ Measure.ae_ae_of_ae_prod
      ((measurePreserving_append E k l).quasiMeasurePreserving.ae (h.abs_term_le (k + l)))
  filter_upwards [h1, ae_all_iff.2 (h.ae_append k)] with z hz1 hz2
  have hpre (l : ℕ) : Measurable fun w : Fin l → ℂ ↦ Fin.append z w :=
    (measurable_append k l).comp measurable_prodMk_left
  set I : ℕ → ℝ := fun n ↦ ∫ u, ρ (k + n) (Fin.append z u) ∂windowMeasure E n with hI
  have hIb (n : ℕ) : |I n| ≤ C ^ (k + n) * a ^ n := by
    have h2 := norm_integral_le_of_norm_le_const (μ := windowMeasure E n) (C := C ^ (k + n))
      (f := fun u ↦ ρ (k + n) (Fin.append z u)) (hz2 n)
    rwa [windowMeasure_real_univ, Real.norm_eq_abs] at h2
  -- the terms of the series for `j_{k+l}`, integrated over `E^l`
  have hterm (l m : ℕ) : ∫ w, janossyTerm ρ E (k + l) m (Fin.append z w) ∂windowMeasure E l =
      (-1) ^ m / m.factorial * I (l + m) := by
    simp only [janossyTerm]
    rw [integral_const_mul]
    congr 1
    have hmp := measurePreserving_append E l m
    have hm : AEStronglyMeasurable (fun y : Fin (l + m) → ℂ ↦ ρ (k + (l + m)) (Fin.append z y))
        (windowMeasure E (l + m)) :=
      ((h.measurable _).comp (hpre _)).aestronglyMeasurable
    have hi : Integrable (fun y : Fin (l + m) → ℂ ↦ ρ (k + (l + m)) (Fin.append z y))
        (windowMeasure E (l + m)) := Integrable.of_bound hm _ (hz2 (l + m))
    have hi' := (hmp.integrable_comp hm).2 hi
    have h3 := integral_map (μ := (windowMeasure E l).prod (windowMeasure E m))
      hmp.measurable.aemeasurable (f := fun y ↦ ρ (k + (l + m)) (Fin.append z y))
      (by rw [hmp.map_eq]; exact hm)
    rw [hmp.map_eq] at h3
    rw [hI]
    beta_reduce
    rw [h3]
    refine Eq.trans ?_ (integral_prod _ hi').symm
    refine integral_congr_ae (ae_of_all _ fun w ↦ integral_congr_ae (ae_of_all _ fun u ↦ ?_))
    beta_reduce
    rw [Fin.append_assoc]
    exact apply_comp_cast ρ _ _
  have hint (l : ℕ) : HasSum (fun m ↦ (-1 : ℝ) ^ m / m.factorial * I (l + m))
      (∫ w, janossy ρ E (k + l) (Fin.append z w) ∂windowMeasure E l) := by
    have hb (m : ℕ) : ∀ᵐ w ∂windowMeasure E l, ‖janossyTerm ρ E (k + l) m (Fin.append z w)‖ ≤
        C ^ (k + l) * ((C * a) ^ m / m.factorial) := (hz1 l).mono fun w hw ↦ hw m
    have h4 := hasSum_integral_of_summable_integral_norm (μ := windowMeasure E l)
      (F := fun m w ↦ janossyTerm ρ E (k + l) m (Fin.append z w))
      (fun m ↦ Integrable.of_bound
        ((h.measurable_term (k + l) m).comp (hpre l)).aestronglyMeasurable _ (hb m)) ?_
    · simp_rw [hterm] at h4
      exact h4
    · refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_bound C a (k + l)).mul_right (a ^ l))
      have h5 := norm_integral_le_of_norm_le_const (μ := windowMeasure E l)
        (f := fun w ↦ ‖janossyTerm ρ E (k + l) m (Fin.append z w)‖) (by simpa using hb m)
      rw [windowMeasure_real_univ] at h5
      exact (le_abs_self _).trans h5
  -- the double series
  set f : ℕ × ℕ → ℝ := fun p ↦ (p.1.factorial : ℝ)⁻¹ *
    ((-1) ^ p.2 / p.2.factorial * I (p.1 + p.2)) with hf
  have hfs : Summable f := by
    have h6 : Summable fun p : ℕ × ℕ ↦ C ^ k * ((C * a) ^ p.1 / p.1.factorial *
        ((C * a) ^ p.2 / p.2.factorial)) :=
      ((Real.summable_pow_div_factorial (C * a)).mul_of_nonneg
        (Real.summable_pow_div_factorial (C * a)) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)).mul_left _
    refine Summable.of_norm_bounded h6 fun p ↦ ?_
    obtain ⟨l, m⟩ := p
    simp only [hf]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_inv,
      Real.norm_natCast, Real.norm_natCast, Real.norm_eq_abs]
    calc (l.factorial : ℝ)⁻¹ * (1 / m.factorial * |I (l + m)|)
        ≤ (l.factorial : ℝ)⁻¹ * (1 / m.factorial * (C ^ (k + (l + m)) * a ^ (l + m))) := by
          gcongr
          exact hIb _
      _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
  have h7 : HasSum (fun l : ℕ ↦ (l.factorial : ℝ)⁻¹ *
      ∫ w, janossy ρ E (k + l) (Fin.append z w) ∂windowMeasure E l) (∑' p, f p) :=
    hfs.hasSum.prod_fiberwise fun l ↦ (hint l).mul_left _
  have h8 : HasSum (fun n ↦ ∑ p ∈ Finset.antidiagonal n, f p) (∑' p, f p) := by
    have h9 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hfs.hasSum
    refine (h9.sigma fun n ↦ hasSum_fintype _).congr_fun fun n ↦ ?_
    exact (Finset.sum_coe_sort (Finset.antidiagonal n) f).symm
  have h10 (n : ℕ) : ∑ p ∈ Finset.antidiagonal n, f p = if n = 0 then I 0 else 0 := by
    have h11 : ∑ p ∈ Finset.antidiagonal n, f p = (∑ p ∈ Finset.antidiagonal n,
        ((p.1.factorial : ℝ)⁻¹ * ((-1) ^ p.2 / p.2.factorial))) * I n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hf]
      beta_reduce
      rw [Finset.mem_antidiagonal.1 hp, mul_assoc]
    rw [h11, sum_antidiagonal_alternating]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  simp_rw [h10] at h8
  have h12 : I 0 = ρ k z := by
    rw [hI]
    beta_reduce
    have h13 (u : Fin 0 → ℂ) : ρ (k + 0) (Fin.append z u) = ρ k z := by
      rw [Fin.append_right_nil z u rfl]
      exact apply_comp_cast ρ _ z
    simp_rw [h13]
    rw [integral_const, windowMeasure_real_univ, pow_zero, one_smul]
  rw [h8.unique (hasSum_ite_eq 0 (I 0)), h12] at h7
  exact h7

/-- Source 1670-1671, total mass: if `ρ_0 = 1`, then `∑_k 1/k! ∫_{E^k} j_k = 1`. -/
theorem WindowBound.hasSum_integral_janossy (h : WindowBound ρ E C) (h0 : ∀ z, ρ 0 z = 1) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ∫ z, janossy ρ E k z ∂windowMeasure E k) 1 := by
  have h1 := h.hasSum_integral_janossy_append 0
  have h2 : (windowMeasure E 0) ≠ 0 := by
    intro h3
    have h4 := windowMeasure_real_univ E 0
    rw [h3] at h4
    simp at h4
  have : NeZero (windowMeasure E 0) := ⟨h2⟩
  obtain ⟨z, hz⟩ := h1.exists
  rw [h0 z] at hz
  refine hz.congr_fun fun l ↦ ?_
  congr 1
  have h5 (w : Fin l → ℂ) : janossy ρ E (0 + l) (Fin.append z w) = janossy ρ E l w := by
    rw [Fin.append_left_nil z w rfl]
    exact apply_comp_cast (janossy ρ E) _ w
  simp_rw [h5]

end AKMW.Processes

end
