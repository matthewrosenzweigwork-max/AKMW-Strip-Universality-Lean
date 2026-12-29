module

public import AKMW.Defs.DI
public import AKMW.Defs.IsStripInterval
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The second derivative of `d_I²` on the line (1044-1046)

`∫ d_I² f'' = 2 ∫_{ℝ \ I} f` for `f` of class `C²` with compact support.
-/

open MeasureTheory Filter Topology Set Metric

public section

namespace AKMW.Limit

variable {S : Set ℝ} {f f' f'' : ℝ → ℝ}

theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

theorem half_line (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (hs : HasCompactSupport f) (b : ℝ) :
    ∫ x in Ioi b, (x - b) ^ 2 * f'' x = 2 * ∫ x in Ioi b, f x ∧
      ∫ x in Iic b, (x - b) ^ 2 * f'' x = 2 * ∫ x in Iic b, f x := by
  have hf' : f' = deriv f := funext fun x ↦ (h1 x).deriv.symm
  have hf'' : f'' = deriv f' := funext fun x ↦ (h2 x).deriv.symm
  have hs1 : HasCompactSupport f' := hf' ▸ hs.deriv
  have hs2 : HasCompactSupport f'' := hf'' ▸ hs1.deriv
  have c0 : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (h1 x).continuousAt
  have c1 : Continuous f' := continuous_iff_continuousAt.2 fun x ↦ (h2 x).continuousAt
  let G : ℝ → ℝ := fun x ↦ (x - b) ^ 2 * f' x - 2 * ((x - b) * f x)
  have hG : ∀ x, HasDerivAt G ((x - b) ^ 2 * f'' x - 2 * f x) x := fun x ↦ by
    have d1 : HasDerivAt (fun x ↦ x - b) 1 x := (hasDerivAt_id x).sub_const b
    have d2 := ((d1.pow 2).mul (h2 x)).sub ((d1.mul (h1 x)).const_mul 2)
    refine (d2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    · simp; ring
    · simp [G]
  have hGs : HasCompactSupport G := by
    refine HasCompactSupport.sub (f := fun x ↦ (x - b) ^ 2 * f' x)
      (f' := fun x ↦ 2 * ((x - b) * f x)) hs1.mul_left ?_
    exact (hs.mul_left (f := fun x ↦ x - b)).mul_left (f := fun _ ↦ (2 : ℝ))
  have i1 : Integrable (fun x ↦ (x - b) ^ 2 * f'' x) :=
    (by fun_prop : Continuous fun x ↦ (x - b) ^ 2 * f'' x).integrable_of_hasCompactSupport
      hs2.mul_left
  have i2 : Integrable (fun x ↦ 2 * f x) :=
    (c0.integrable_of_hasCompactSupport hs).const_mul 2
  have hGb : G b = 0 := by simp [G]
  have ht : Tendsto G atTop (𝓝 0) := hGs.is_zero_at_infty.mono_left atTop_le_cocompact
  have ht' : Tendsto G atBot (𝓝 0) := hGs.is_zero_at_infty.mono_left atBot_le_cocompact
  have e1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b) (fun x _ ↦ hG x)
    (i1.sub i2).integrableOn ht
  have e2 := integral_Iic_of_hasDerivAt_of_tendsto' (a := b) (fun x _ ↦ hG x)
    (i1.sub i2).integrableOn ht'
  rw [integral_sub i1.integrableOn i2.integrableOn, integral_const_mul, hGb] at e1 e2
  constructor <;> linarith

/-- The points to the right of `S`: none, or a half-line starting in `S`. -/
theorem right_part (hc : IsClosed S) (hne : S.Nonempty) :
    {x | ∀ s ∈ S, s < x} = ∅ ∨
      ∃ b, {x | ∀ s ∈ S, s < x} = Ioi b ∧ ∀ x ∈ Ioi b, dI S x = x - b := by
  by_cases hb : BddAbove S
  · right
    have hbS : sSup S ∈ S := hc.csSup_mem hne hb
    refine ⟨sSup S, ?_, fun x hx ↦ ?_⟩
    · ext x
      exact ⟨fun h ↦ h _ hbS, fun h s hs ↦ (le_csSup hb hs).trans_lt h⟩
    · have hx' : sSup S < x := hx
      refine le_antisymm ?_ ((le_infDist hne).2 fun y hy ↦ ?_)
      · refine (infDist_le_dist_of_mem hbS).trans_eq ?_
        rw [Real.dist_eq, abs_of_pos (by linarith)]
      · have := le_csSup hb hy
        rw [Real.dist_eq]
        exact (by linarith : x - sSup S ≤ x - y).trans (le_abs_self _)
  · left
    refine eq_empty_of_forall_notMem fun x hx ↦ hb ⟨x, fun s hs ↦ (hx s hs).le⟩

theorem left_part (hc : IsClosed S) (hne : S.Nonempty) :
    {x | ∀ s ∈ S, x < s} = ∅ ∨
      ∃ b, {x | ∀ s ∈ S, x < s} = Iio b ∧ ∀ x ∈ Iio b, dI S x = b - x := by
  by_cases hb : BddBelow S
  · right
    have hbS : sInf S ∈ S := hc.csInf_mem hne hb
    refine ⟨sInf S, ?_, fun x hx ↦ ?_⟩
    · ext x
      exact ⟨fun h ↦ h _ hbS, fun h s hs ↦ lt_of_lt_of_le h (csInf_le hb hs)⟩
    · have hx' : x < sInf S := hx
      refine le_antisymm ?_ ((le_infDist hne).2 fun y hy ↦ ?_)
      · refine (infDist_le_dist_of_mem hbS).trans_eq ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      · have := csInf_le hb hy
        rw [Real.dist_eq, abs_sub_comm]
        exact (by linarith : sInf S - x ≤ y - x).trans (le_abs_self _)
  · left
    refine eq_empty_of_forall_notMem fun x hx ↦ hb ⟨x, fun s hs ↦ (hx s hs).le⟩

theorem compl_eq_parts (ho : S.OrdConnected) :
    Sᶜ = {x | ∀ s ∈ S, x < s} ∪ {x | ∀ s ∈ S, s < x} := by
  ext x
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq]
  constructor
  · intro hx
    by_contra! hcon
    obtain ⟨⟨s, hs, hsx⟩, t, ht, hxt⟩ := hcon
    exact hx (ho.out hs ht ⟨hsx, hxt⟩)
  · rintro (h | h) hx
    · exact lt_irrefl _ (h x hx)
    · exact lt_irrefl _ (h x hx)

theorem dI_eq_zero {x : ℝ} (hx : x ∈ S) : dI S x = 0 := infDist_zero_of_mem hx

theorem continuous_dI (S : Set ℝ) : Continuous (dI S) := continuous_infDist_pt S

/-- The weak second derivative of `d_I²`. -/
theorem integral_dI_sq_mul (hcl : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty)
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (hs : HasCompactSupport f) :
    ∫ x, dI S x ^ 2 * f'' x = 2 * ∫ x in Sᶜ, f x := by
  have hf' : f' = deriv f := funext fun x ↦ (h1 x).deriv.symm
  have hf'' : f'' = deriv f' := funext fun x ↦ (h2 x).deriv.symm
  have hs2 : HasCompactSupport f'' := hf'' ▸ (hf' ▸ hs.deriv : HasCompactSupport f').deriv
  have c0 : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (h1 x).continuousAt
  have hd := continuous_dI S
  have i1 : Integrable (fun x ↦ dI S x ^ 2 * f'' x) :=
    (by fun_prop : Continuous fun x ↦ dI S x ^ 2 * f'' x).integrable_of_hasCompactSupport
      hs2.mul_left
  have i2 : Integrable f := c0.integrable_of_hasCompactSupport hs
  set L := {x | ∀ s ∈ S, x < s} with hL
  set R := {x | ∀ s ∈ S, s < x} with hR
  have hRm : MeasurableSet R := by
    rcases right_part hcl hne with h | ⟨b, h, -⟩ <;> rw [hR, h]
    · exact MeasurableSet.empty
    · exact measurableSet_Ioi
  have hLR : Disjoint L R := by
    obtain ⟨s, hsS⟩ := hne
    exact Set.disjoint_left.2 fun x hx hx' ↦ lt_asymm (hx s hsS) (hx' s hsS)
  have eR : ∫ x in R, dI S x ^ 2 * f'' x = 2 * ∫ x in R, f x := by
    rcases right_part hcl hne with h | ⟨b, h, hb⟩
    · rw [hR, h]; simp
    · rw [hR, h, ← (half_line h1 h2 hc hs b).1]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp only [hb x hx]
  have eL : ∫ x in L, dI S x ^ 2 * f'' x = 2 * ∫ x in L, f x := by
    rcases left_part hcl hne with h | ⟨b, h, hb⟩
    · rw [hL, h]; simp
    · rw [hL, h, ← integral_Iic_eq_integral_Iio (f := f), ← (half_line h1 h2 hc hs b).2,
        integral_Iic_eq_integral_Iio]
      refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      simp only [hb x hx]; ring
  have eS : ∫ x in S, dI S x ^ 2 * f'' x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [dI_eq_zero hx]; ring
  rw [← integral_add_compl hcl.measurableSet i1, eS, zero_add, compl_eq_parts ho,
    setIntegral_union hLR hRm i1.integrableOn i1.integrableOn,
    setIntegral_union hLR hRm i2.integrableOn i2.integrableOn, eL, eR]
  ring

end AKMW.Limit

end
