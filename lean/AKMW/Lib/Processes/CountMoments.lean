module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Cast

/-!
# Factorial moments determine the law of a vector of counts

Two laws on `ℕ^m` with a finite moment `𝔼 2^{c₁ + ⋯ + c_m}` and with the same mixed factorial
moments have the same generating function on `[0, 1]^m`.
-/

open MeasureTheory Finset
open scoped ENNReal

public section

namespace AKMW.Processes

/-- The binomial expansion in falling factorials: `∑ₖ uᵏ / k! · a (a - 1) ⋯ (a - k + 1) = (1 + u)ᵃ`. -/
theorem hasSum_descFactorial (u : ℝ) (a : ℕ) :
    HasSum (fun k : ℕ ↦ u ^ k / k.factorial * (a.descFactorial k : ℝ)) ((1 + u) ^ a) := by
  have h : HasSum (fun k : ℕ ↦ u ^ k / k.factorial * (a.descFactorial k : ℝ))
      (∑ k ∈ range (a + 1), u ^ k / k.factorial * (a.descFactorial k : ℝ)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hk)]; simp
  convert h using 1
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [one_pow, mul_one, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- A falling factorial is at most `k! 2ᵃ`. -/
theorem descFactorial_le (a k : ℕ) : (a.descFactorial k : ℝ) ≤ k.factorial * 2 ^ a := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  gcongr
  exact_mod_cast Nat.choose_le_two_pow a k

variable {m : ℕ}

/-- One coordinate of the generating function, expanded in factorial moments. -/
theorem integral_mul_one_add_pow {ν : Measure (Fin m → ℕ)}
    (hexp : ∫⁻ c, 2 ^ (∑ i, c i) ∂ν ≠ ∞) (i₀ : Fin m) {u : ℝ} (hu : |u| ≤ 1)
    {g : (Fin m → ℕ) → ℝ} {C : ℝ} (hg : ∀ c, |g c| * 2 ^ c i₀ ≤ C * 2 ^ (∑ i, c i)) :
    ∫ c, g c * (1 + u) ^ c i₀ ∂ν =
      ∑' k : ℕ, u ^ k / k.factorial * ∫ c, g c * ((c i₀).descFactorial k : ℝ) ∂ν := by
  have hs (c : Fin m → ℕ) : HasSum
      (fun k : ℕ ↦ u ^ k / k.factorial * (g c * ((c i₀).descFactorial k : ℝ)))
      (g c * (1 + u) ^ c i₀) := by
    convert (hasSum_descFactorial u (c i₀)).mul_left (g c) using 1
    ext k; ring
  simp_rw [← integral_const_mul]
  rw [← integral_tsum (fun k ↦ Measurable.of_discrete.aestronglyMeasurable) ?_]
  · exact integral_congr_ae (ae_of_all _ fun c ↦ (hs c).tsum_eq.symm)
  · rw [← lintegral_tsum fun k ↦ Measurable.of_discrete.aemeasurable]
    have hC : ∀ c, ∑' k : ℕ, ‖u ^ k / k.factorial * (g c * ((c i₀).descFactorial k : ℝ))‖ₑ ≤
        ENNReal.ofReal C * 2 ^ (∑ i, c i) := by
      intro c
      have h1 : HasSum (fun k : ℕ ↦ ‖u ^ k / k.factorial * (g c * ((c i₀).descFactorial k : ℝ))‖)
          (|g c| * (1 + |u|) ^ c i₀) := by
        convert (hasSum_descFactorial |u| (c i₀)).mul_left |g c| using 1
        ext k
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
        ring
      have h2 : ∑' k : ℕ, ‖u ^ k / k.factorial * (g c * ((c i₀).descFactorial k : ℝ))‖ₑ =
          ENNReal.ofReal (|g c| * (1 + |u|) ^ c i₀) := by
        rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h1.summable]
        exact tsum_congr fun k ↦ (ofReal_norm _).symm
      rw [h2]
      have h3 : ENNReal.ofReal C * 2 ^ (∑ i, c i) = ENNReal.ofReal (C * 2 ^ (∑ i, c i)) := by
        rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
      rw [h3]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hg c))
      gcongr
      linarith
    refine ((lintegral_mono hC).trans_lt ?_).ne
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hexp.lt_top

/-- Two laws of count vectors with a finite moment `𝔼 2^{∑ cᵢ}` and equal factorial moments have
equal generating functions, coordinate by coordinate. -/
theorem integral_prod_ite_eq {ν ν' : Measure (Fin m → ℕ)}
    (hexp : ∫⁻ c, 2 ^ (∑ i, c i) ∂ν ≠ ∞) (hexp' : ∫⁻ c, 2 ^ (∑ i, c i) ∂ν' ≠ ∞)
    (h : ∀ l : Fin m → ℕ, ∫ c, ∏ i, ((c i).descFactorial (l i) : ℝ) ∂ν =
      ∫ c, ∏ i, ((c i).descFactorial (l i) : ℝ) ∂ν')
    {u : Fin m → ℝ} (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 0) (I : Finset (Fin m)) (l : Fin m → ℕ) :
    ∫ c, ∏ i, (if i ∈ I then (1 + u i) ^ c i else ((c i).descFactorial (l i) : ℝ)) ∂ν =
      ∫ c, ∏ i, (if i ∈ I then (1 + u i) ^ c i else ((c i).descFactorial (l i) : ℝ)) ∂ν' := by
  induction I using Finset.induction_on generalizing l with
  | empty => simpa using h l
  | insert i₀ I hi₀ ih =>
    set g : (Fin m → ℕ) → ℝ := fun c ↦ ∏ i ∈ univ.erase i₀,
      (if i ∈ I then (1 + u i) ^ c i else ((c i).descFactorial (l i) : ℝ)) with hgdef
    have hprod (c : Fin m → ℕ) :
        ∏ i, (if i ∈ insert i₀ I then (1 + u i) ^ c i else ((c i).descFactorial (l i) : ℝ)) =
          g c * (1 + u i₀) ^ c i₀ := by
      rw [← prod_erase_mul _ _ (mem_univ i₀), ite_eq_left (mem_insert_self _ _), hgdef]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      simp only [mem_insert, (ne_of_mem_erase hi), false_or]
    have hterm (k : ℕ) (c : Fin m → ℕ) : g c * ((c i₀).descFactorial k : ℝ) =
        ∏ i, (if i ∈ I then (1 + u i) ^ c i
          else ((c i).descFactorial (Function.update l i₀ k i) : ℝ)) := by
      rw [← prod_erase_mul _ _ (mem_univ i₀), ite_eq_right hi₀, Function.update_self, hgdef]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_erase hi)]
    have hbound (c : Fin m → ℕ) :
        |g c| * 2 ^ c i₀ ≤ (∏ i ∈ univ.erase i₀, ((l i).factorial : ℝ)) * 2 ^ (∑ i, c i) := by
      rw [← prod_pow_eq_pow_sum, ← prod_erase_mul _ _ (mem_univ i₀), ← mul_assoc,
        ← prod_mul_distrib, hgdef, abs_prod]
      gcongr with i hi
      split_ifs
      · have h1 : 0 ≤ 1 + u i := by linarith [(hu i).1]
        rw [abs_of_nonneg (pow_nonneg h1 _)]
        have h2 : (1 + u i) ^ c i ≤ 1 := pow_le_one₀ h1 (by linarith [(hu i).2])
        have h3 : (1 : ℝ) ≤ (l i).factorial := by exact_mod_cast (l i).factorial_pos
        have h4 : (1 : ℝ) ≤ 2 ^ c i := one_le_pow₀ (by norm_num)
        nlinarith
      · rw [Nat.abs_cast]
        exact descFactorial_le _ _
    have habs : |u i₀| ≤ 1 := abs_le.2 ⟨(hu i₀).1, (hu i₀).2.trans zero_le_one⟩
    simp_rw [hprod]
    rw [integral_mul_one_add_pow hexp i₀ habs hbound, integral_mul_one_add_pow hexp' i₀ habs hbound]
    refine tsum_congr fun k ↦ ?_
    simp_rw [hterm]
    rw [ih]

end AKMW.Processes

end
