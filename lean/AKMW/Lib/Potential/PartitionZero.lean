module

public import AKMW.Lib.Potential.Asymptotics
public import AKMW.Defs.Partition
public import TauCeti.MeasureTheory.Integral.Pi

/-!
# The partition function for `λ_N = 0` is infinite (paper 471-474)

The Gibbs density is bounded below by a product: `N - 1` points are kept in fixed disjoint discs and
the remaining point ranges over the exterior of a large disc, where the density is at least a
constant times `|Z|^{-2}`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ}

/-- A lower bound for the interaction when one point is at distance `≥ t` from the others, which
have mutual distances `≥ 1`. -/
theorem pow_le_interaction {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι) (x : ι → ℂ) {t : ℝ≥0∞}
    (h1 : ∀ i ≠ l, ∀ j ≠ l, i ≠ j → 1 ≤ ‖x i - x j‖ₑ) (h2 : ∀ i ≠ l, t ≤ ‖x l - x i‖ₑ) :
    (t ^ (Fintype.card ι - 1)) ^ 2 ≤ interaction x := by
  have hG : interaction x = ∏ i, ∏ j, if i ≠ j then ‖x i - x j‖ₑ else 1 := by
    rw [interaction, ← Fintype.prod_prod_type
      (f := fun e : ι × ι ↦ if e.1 ≠ e.2 then ‖x e.1 - x e.2‖ₑ else 1), Finset.prod_ite,
      Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext e
    simp [Finset.mem_offDiag]
  have hl : t ^ (Fintype.card ι - 1) ≤ ∏ j, if l ≠ j then ‖x l - x j‖ₑ else 1 := by
    calc t ^ (Fintype.card ι - 1) = ∏ j, if l ≠ j then t else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_ne,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod fun j _ ↦ by
          split_ifs with h
          · exact h2 j (Ne.symm h)
          · exact le_rfl
  have hi : ∀ i ≠ l, t ≤ ∏ j, if i ≠ j then ‖x i - x j‖ₑ else 1 := fun i hi ↦ by
    calc t = ∏ j, if j = l then t else 1 := by
          rw [Finset.prod_ite_eq' Finset.univ l fun _ ↦ t, ite_eq_left (Finset.mem_univ l)]
      _ ≤ _ := Finset.prod_le_prod fun j _ ↦ by
          by_cases hj : j = l
          · subst hj
            rw [ite_eq_left rfl, ite_eq_left hi, eNorm_sub_rev]
            exact h2 i hi
          · rw [ite_eq_right hj]
            split_ifs with h
            · exact h1 i hi j hj h
            · exact le_rfl
  calc (t ^ (Fintype.card ι - 1)) ^ 2 = ∏ i, if i = l then t ^ (Fintype.card ι - 1) else t := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_eq',
          ite_eq_left (Finset.mem_univ l), Finset.card_singleton, pow_one, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, sq]
    _ ≤ interaction x := by
        rw [hG]
        refine Finset.prod_le_prod fun i _ ↦ ?_
        by_cases hil : i = l
        · subst hil; rw [ite_eq_left rfl]; exact hl
        · rw [ite_eq_right hil]; exact hi i hil

/-- `∫ c |Z|^{-2} dA = ∞` over the exterior of a disc. -/
theorem lintegral_exterior_eq_top {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ z in (ball (0 : ℂ) a)ᶜ, ENNReal.ofReal (c * (‖z‖ ^ 2)⁻¹) ∂area = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  set b := a * Real.exp (r / (2 * c)) with hb
  have hab : a ≤ b := le_mul_of_one_le_right ha.le (Real.one_le_exp (by positivity))
  have h1 : ∫⁻ z in ball (0 : ℂ) b \ ball 0 a, ENNReal.ofReal (c * (‖z‖ ^ 2)⁻¹) ∂area = r := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_annulus ha).const_mul c)
      (.of_forall fun z ↦ by positivity), integral_const_mul, integral_annulus ha hab, hb,
      Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left]
    rw [show c * (2 * ((r : ℝ) / (2 * c))) = r by field_simp, ENNReal.ofReal_coe_nnreal]
  rw [← h1]
  exact lintegral_mono_set fun z hz ↦ hz.2

/-- The partition function of `e^{-N Q̂}` for `N` points is infinite. -/
theorem IsMinimizer.partition_expWeight (h : IsMinimizer Q σ) {N : ℕ} (hN : 1 ≤ N) :
    partition (expWeight (hatQ Q σ) N) N = ⊤ := by
  set l : Fin N := ⟨0, hN⟩ with hl
  set ℓ := Real.exp (-(N * potConst Q σ)) with hℓ
  have hℓ0 : 0 < ℓ := Real.exp_pos _
  have h1 : ∀ᶠ z in cocompact ℂ, ℓ / 2 < Real.exp (-(N * realHat Q σ z)) * (‖z‖ ^ 2) ^ N :=
    (h.tendsto_exp_mul N).eventually_const_lt (by linarith)
  rw [← Metric.cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h1
  obtain ⟨r, -, hr⟩ := h1
  obtain ⟨C, hC⟩ := h.exists_realHat_le
  set B : ℝ := 3 * N + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set a := max r (2 * B) with ha
  have ha0 : 0 < a := (by linarith : 0 < 2 * B).trans_le (le_max_right _ _)
  set b := Real.exp (-(N * (C + 2 * B))) with hb
  set c := ℓ / 2 * b ^ (N - 1) / 4 ^ (N - 1) with hc
  have hc0 : 0 < c := by positivity
  -- the product minorant
  set f : Fin N → ℂ → ℝ≥0∞ := fun i ↦ if i = l
    then (ball (0 : ℂ) a)ᶜ.indicator fun z ↦ ENNReal.ofReal (c * (‖z‖ ^ 2)⁻¹)
    else (ball (3 * (i : ℂ)) 1).indicator fun _ ↦ 1 with hf
  have hfl : f l = (ball (0 : ℂ) a)ᶜ.indicator fun z ↦ ENNReal.ofReal (c * (‖z‖ ^ 2)⁻¹) :=
    ite_eq_left rfl
  have hfi : ∀ i ≠ l, f i = (ball (3 * (i : ℂ)) 1).indicator fun _ ↦ 1 := fun i hi ↦
    ite_eq_right hi
  have hfm : ∀ i, Measurable (f i) := by
    intro i
    by_cases hi : i = l
    · rw [hi, hfl]
      exact (((measurable_norm.pow_const 2).inv.const_mul c).ennreal_ofReal).indicator
        measurableSet_ball.compl
    · rw [hfi i hi]; exact measurable_const.indicator measurableSet_ball
  have hle : ∀ x : Fin N → ℂ, ∏ i, f i (x i) ≤ gibbsDensity (expWeight (hatQ Q σ) N) x := by
    intro x
    by_cases hz : ∏ i, f i (x i) = 0
    · rw [hz]; exact zero_le
    have hne : ∀ i, f i (x i) ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.1 hz i (Finset.mem_univ i)
    have hxl : a ≤ ‖x l‖ := by
      by_contra hcon
      refine hne l ?_
      rw [hfl, indicator_of_notMem]
      rw [mem_compl_iff, not_not, mem_ball_zero_iff]
      exact not_le.1 hcon
    have hxi : ∀ i ≠ l, x i ∈ ball (3 * (i : ℂ)) 1 := fun i hi ↦ by
      by_contra hcon
      exact hne i (by rw [hfi i hi, indicator_of_notMem hcon])
    have hxB : ∀ i ≠ l, ‖x i‖ ≤ B := fun i hi ↦ by
      have h2 := hxi i hi
      rw [mem_ball, dist_eq_norm] at h2
      have h3 : ‖(3 * (i : ℂ))‖ = 3 * (i : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]; norm_num
      have h4 : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast i.2.le
      have h5 := norm_sub_norm_le (x i) (3 * (i : ℂ))
      rw [h3] at h5
      rw [hB]; linarith
    have hsep : ∀ i ≠ l, ∀ j ≠ l, i ≠ j → 1 ≤ ‖x i - x j‖ₑ := by
      intro i hi j hj hij
      have h2 := hxi i hi
      have h3 := hxi j hj
      rw [mem_ball, dist_eq_norm] at h2 h3
      have h4 : 1 ≤ ‖((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)‖ := by
        have h5 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
          rw [sub_ne_zero]; exact_mod_cast fun h6 ↦ hij (Fin.ext h6)
        have h7 : ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) =
            ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℂ) := by push_cast; ring
        rw [h7, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs h5
      have h8 : (3 * ((i : ℕ) : ℂ) - 3 * ((j : ℕ) : ℂ)) =
          (x i - x j) - (x i - 3 * ((i : ℕ) : ℂ)) + (x j - 3 * ((j : ℕ) : ℂ)) := by ring
      have h9 : ‖(3 * ((i : ℕ) : ℂ) - 3 * ((j : ℕ) : ℂ))‖ = 3 * ‖((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)‖ := by
        rw [← mul_sub, norm_mul]; norm_num
      have h10 := norm_add_le ((x i - x j) - (x i - 3 * ((i : ℕ) : ℂ))) (x j - 3 * ((j : ℕ) : ℂ))
      have h11 := norm_sub_le (x i - x j) (x i - 3 * ((i : ℕ) : ℂ))
      rw [← h8, h9] at h10
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hfar : ∀ i ≠ l, ENNReal.ofReal (‖x l‖ / 2) ≤ ‖x l - x i‖ₑ := fun i hi ↦ by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : 2 * B ≤ ‖x l‖ := (le_max_right _ _).trans hxl
      linarith [norm_sub_norm_le (x l) (x i), hxB i hi]
    have hint := pow_le_interaction l x hsep hfar
    rw [Fintype.card_fin] at hint
    have hx0 : 0 < ‖x l‖ := ha0.trans_le hxl
    -- the weights
    have hw : ENNReal.ofReal (Real.exp (-(N * realHat Q σ (x l))) * b ^ (N - 1)) ≤
        ∏ i, expWeight (hatQ Q σ) N (x i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), h.expWeight_hatQ,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' le_rfl ?_
      calc ENNReal.ofReal (b ^ (N - 1)) = ∏ _i ∈ Finset.univ.erase l, ENNReal.ofReal b := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, ENNReal.ofReal_pow (Real.exp_pos _).le]
        _ ≤ _ := Finset.prod_le_prod fun i hi ↦ by
            rw [h.expWeight_hatQ]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
            linarith [hC (x i), hxB i (Finset.ne_of_mem_erase hi)]
    have hprod : ∏ i, f i (x i) = ENNReal.ofReal (c * (‖x l‖ ^ 2)⁻¹) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hfl, indicator_of_mem,
        Finset.prod_eq_one, mul_one]
      · intro i hi
        rw [hfi i (Finset.ne_of_mem_erase hi),
          indicator_of_mem (hxi i (Finset.ne_of_mem_erase hi))]
      · rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hxl
    rw [hprod, gibbsDensity]
    refine le_trans ?_ (mul_le_mul' hint hw)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := (hr (show r ≤ ‖x l‖ from (le_max_left _ _).trans hxl)).le
    have h3 : (‖x l‖ ^ 2) ^ N = (‖x l‖ ^ 2) ^ (N - 1) * ‖x l‖ ^ 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    have h4 : ((‖x l‖ / 2) ^ (N - 1)) ^ 2 = (‖x l‖ ^ 2) ^ (N - 1) / 4 ^ (N - 1) := by
      rw [← pow_mul, mul_comm (N - 1) 2, pow_mul, div_pow, div_pow]; norm_num
    rw [h3] at h2
    have hb0 : 0 < b := Real.exp_pos _
    rw [h4, hc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ℓ / 2 * b ^ (N - 1) / 4 ^ (N - 1)
        ≤ (Real.exp (-(N * realHat Q σ (x l))) * ((‖x l‖ ^ 2) ^ (N - 1) * ‖x l‖ ^ 2)) *
          b ^ (N - 1) / 4 ^ (N - 1) := by gcongr
      _ = _ := by ring
  have hpi : ∫⁻ x : Fin N → ℂ, ∏ i, f i (x i) ∂Measure.pi (fun _ ↦ area) = ⊤ := by
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin N ↦ area) hfm,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hfl,
      lintegral_indicator measurableSet_ball.compl, lintegral_exterior_eq_top ha0 hc0]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun i hi ↦ ?_)
    rw [hfi i (Finset.ne_of_mem_erase hi), lintegral_indicator measurableSet_ball,
      setLIntegral_const, one_mul]
    exact (measure_ball_pos area _ one_pos).ne'
  rw [partition, eq_top_iff, ← hpi]
  exact lintegral_mono hle

/-- N15 (471-478): the partition function for `λ_N = 0` is infinite. -/
theorem partition_zero {D : Set ℂ} (hset : FreeSetting Q σ D) {N : ℕ} (hN : 1 ≤ N) :
    partition (weight Q σ D N 0) N = ⊤ := by
  have h1 : interp Q σ 0 = hatQ Q σ := by
    funext z
    rw [interp, EReal.coe_ennreal_zero, zero_mul, add_zero]
  rw [weight, ite_eq_right ENNReal.zero_ne_top, h1]
  exact hset.isMinimizer.partition_expWeight hN

end AKMW.Potential

end
