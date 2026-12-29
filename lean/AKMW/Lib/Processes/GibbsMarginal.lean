module

public import AKMW.Lib.Processes.Area
public import AKMW.Lib.Limit.Chart
public import AKMW.Defs.KPoint
public import AKMW.Defs.Gibbs
public import TauCeti.Data.Fin.Sum
public import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Marginals of the Gibbs measure

The Gibbs density is symmetric, so the particles with `k` distinct labels have a density which is
an integral of the Gibbs density over the other particles. In the microscopic chart this gives
`kPoint` as the density of the `k`-th factorial moment measure.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace AKMW.Processes

section Density

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {w : ℂ → ℝ≥0∞}

theorem interaction_comp_equiv (e : ι ≃ κ) (x : κ → ℂ) : interaction (x ∘ e) = interaction x := by
  unfold interaction
  refine Finset.prod_equiv (e.prodCongr e) (fun p ↦ ?_) fun p _ ↦ rfl
  simp [Finset.mem_offDiag]

/-- The Gibbs density is symmetric. -/
theorem gibbsDensity_comp_equiv (w : ℂ → ℝ≥0∞) (e : ι ≃ κ) (x : κ → ℂ) :
    gibbsDensity w (x ∘ e) = gibbsDensity w x := by
  unfold gibbsDensity
  rw [interaction_comp_equiv, ← e.prod_comp fun i ↦ w (x i)]
  rfl

theorem measurable_gibbsDensity (hw : Measurable w) :
    Measurable (gibbsDensity w : (ι → ℂ) → ℝ≥0∞) := by
  unfold gibbsDensity interaction
  refine Measurable.mul (Finset.measurable_fun_prod _ fun e _ ↦ ?_)
    (Finset.measurable_fun_prod _ fun i _ ↦ hw.comp (measurable_pi_apply i))
  have h (i : ι) : Measurable fun x : ι → ℂ ↦ x i := measurable_pi_apply i
  exact ((h e.1).sub (h e.2)).eNorm

end Density

variable {w : ℂ → ℝ≥0∞} {N k : ℕ}

/-- The unnormalized density of `k` particles at given positions. -/
theorem measurable_marginal (hw : Measurable w) (l : ℕ) :
    Measurable fun u : Fin k → ℂ ↦
      ∫⁻ y : Fin l → ℂ, gibbsDensity w (Sum.elim u y) ∂Measure.pi fun _ ↦ area := by
  refine Measurable.lintegral_prod_right'
    (f := fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦ gibbsDensity w (Sum.elim p.1 p.2)) ?_
  refine (measurable_gibbsDensity hw).comp (Measurable.of_eval fun i ↦ ?_)
  cases i with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr i => exact (measurable_pi_apply i).comp measurable_snd

/-- Integrals of functions of the particles with labels `a`. -/
theorem lintegral_comp_gibbs (hw : Measurable w) (a : Fin k ↪ Fin N) {f : (Fin k → ℂ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f (x ∘ a) ∂gibbs w N = (partition w N)⁻¹ *
      ∫⁻ u, f u * ∫⁻ y : Fin (N - k) → ℂ, gibbsDensity w (Sum.elim u y)
        ∂(Measure.pi fun _ ↦ area) ∂Measure.pi fun _ ↦ area := by
  obtain ⟨l, e, he⟩ := a.exists_equiv_sum_fin
  obtain rfl : l = N - k := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  let T := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin (N - k) ↦ ℂ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e)
  have hT : MeasurePreserving T ((Measure.pi fun _ : Fin k ↦ area).prod
      (Measure.pi fun _ : Fin (N - k) ↦ area)) (Measure.pi fun _ : Fin N ↦ area) :=
    (measurePreserving_piCongrLeft (fun _ ↦ area) e).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ ↦ area)
  have hTe (y : Fin k → ℂ) (v : Fin (N - k) → ℂ) : T (y, v) ∘ e = Sum.elim y v := by
    ext s
    simp only [T, MeasurableEquiv.coe_trans, Function.comp_apply,
      MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.piCongrLeft_apply_apply]
    cases s <;> simp
  have hTa (y : Fin k → ℂ) (v : Fin (N - k) → ℂ) : T (y, v) ∘ a = y := by
    ext p
    have := congrFun (hTe y v) (Sum.inl p)
    simpa [he] using this
  have hd := measurable_gibbsDensity (ι := Fin N) hw
  have hfa : Measurable fun x : Fin N → ℂ ↦ f (x ∘ a) :=
    hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (a i))
  rw [gibbs, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hd hfa,
    ← hT.lintegral_comp_emb T.measurableEmbedding]
  congr 1
  refine (lintegral_prod (fun z ↦ (gibbsDensity w * fun x ↦ f (x ∘ a) :
    (Fin N → ℂ) → ℝ≥0∞) (T z))
    ((hd.mul hfa).comp T.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun y ↦ ?_
  have hm : Measurable fun v : Fin (N - k) → ℂ ↦ gibbsDensity w (Sum.elim y v) := by
    refine (measurable_gibbsDensity hw).comp (Measurable.of_eval fun i ↦ ?_)
    cases i with
    | inl i => exact measurable_const
    | inr i => exact measurable_pi_apply i
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun v ↦ ?_
  rw [Pi.mul_apply, hTa, ← gibbsDensity_comp_equiv w e, hTe, mul_comm]

/-- The chart applied to every coordinate multiplies the product area by `s^{2k}`. -/
theorem lintegral_pi_chart (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) (k : ℕ)
    (f : (Fin k → ℂ) → ℝ≥0∞) :
    ENNReal.ofReal (s ^ (2 * k)) *
        ∫⁻ z, f (fun i ↦ chart a s θ (z i)) ∂(Measure.pi fun _ ↦ area) =
      ∫⁻ u, f u ∂Measure.pi fun _ ↦ area := by
  let e : (Fin k → ℂ) ≃ᵐ (Fin k → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (Limit.chartHomeo a hs θ).toMeasurableEquiv
  have he : ⇑e = fun z i ↦ chart a s θ (z i) := rfl
  have hc : area.map (chart a s θ) = ((s ^ 2)⁻¹).toNNReal • area := Limit.map_chart_area a hs θ
  have hmap : (Measure.pi fun _ : Fin k ↦ area).map e =
      ENNReal.ofReal ((s ^ (2 * k))⁻¹) • Measure.pi fun _ : Fin k ↦ area := by
    have : SigmaFinite (area.map (chart a s θ)) := by rw [hc]; infer_instance
    rw [he, Measure.pi_map_pi fun _ ↦ (Limit.continuous_chart a s θ).aemeasurable]
    simp_rw [hc]
    rw [Measure.pi_smul (fun _ ↦ ((s ^ 2)⁻¹).toNNReal) fun _ ↦ area, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.toNNReal_pow (by positivity), inv_pow, ← pow_mul]
    rfl
  have h := lintegral_map_equiv (μ := Measure.pi fun _ : Fin k ↦ area) f e
  rw [hmap, lintegral_smul_measure, smul_eq_mul, he] at h
  have hp : 0 < s ^ (2 * k) := by rw [pow_mul]; positivity
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one,
    one_mul]

/-- O4: `kPoint` is the density of the `k`-th factorial moment measure of the Gibbs measure in the
microscopic chart. -/
theorem kPoint_density (hw : Measurable w) (h0 : partition w N ≠ 0) (htop : partition w N ≠ ∞)
    (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) (k : ℕ) {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∑ e : Fin k ↪ Fin N,
        F (fun i ↦ Complex.exp (-(θ * Complex.I)) * (x (e i) - a) / s) ∂gibbs w N =
      ∫⁻ z, F z * ENNReal.ofReal (kPoint w N a s θ k z) ∂Measure.pi fun _ ↦ area := by
  set J : (Fin k → ℂ) → ℝ≥0∞ := fun u ↦
    ∫⁻ y : Fin (N - k) → ℂ, gibbsDensity w (Sum.elim u y) ∂Measure.pi fun _ ↦ area with hJ
  have hJm : Measurable J := measurable_marginal hw (N - k)
  set ζ : (Fin k → ℂ) → Fin k → ℂ := fun z i ↦ chart a s θ (z i) with hζ
  have hζm : Measurable ζ :=
    Measurable.of_eval fun i ↦ (Limit.continuous_chart a s θ).measurable.comp (measurable_pi_apply i)
  set g : ℂ → ℂ := fun Z ↦ Complex.exp (-(θ * Complex.I)) * (Z - a) / s with hg
  have hgm : Measurable g := by fun_prop
  have hgζ (z : ℂ) : g (chart a s θ z) = z := by
    have h1 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h2 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    simp only [hg, chart]
    rw [div_eq_iff h2]
    linear_combination (s * z) * h1
  have hFg : Measurable fun u : Fin k → ℂ ↦ F (g ∘ u) :=
    hF.comp (Measurable.of_eval fun i ↦ hgm.comp (measurable_pi_apply i))
  -- one choice of labels
  have h1 (e : Fin k ↪ Fin N) : ∫⁻ x, F (fun i ↦ g (x (e i))) ∂gibbs w N =
      (partition w N)⁻¹ * (ENNReal.ofReal (s ^ (2 * k)) *
        ∫⁻ z, F z * J (ζ z) ∂Measure.pi fun _ ↦ area) := by
    rw [show (fun x : Fin N → ℂ ↦ F fun i ↦ g (x (e i))) =
      fun x ↦ (fun u : Fin k → ℂ ↦ F (g ∘ u)) (x ∘ e) from rfl, lintegral_comp_gibbs hw e hFg,
      ← lintegral_pi_chart a hs.ne' θ k]
    congr 2
    refine lintegral_congr fun z ↦ ?_
    congr 2
    exact funext fun i ↦ hgζ (z i)
  have h2 (e : Fin k ↪ Fin N) : Measurable fun x : Fin N → ℂ ↦ F fun i ↦ g (x (e i)) :=
    hF.comp (Measurable.of_eval fun i ↦ hgm.comp (measurable_pi_apply (e i)))
  rw [lintegral_finsetSum _ fun e _ ↦ h2 e]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  -- the marginal density is finite almost everywhere
  have hfin : ∀ᵐ z ∂Measure.pi fun _ : Fin k ↦ area,
      (N.descFactorial k : ℝ≥0∞) * J (ζ z) ≠ ∞ := by
    by_cases hk : k ≤ N
    · obtain ⟨e⟩ : Nonempty (Fin k ↪ Fin N) := ⟨Fin.castLEEmb hk⟩
      have h3 := lintegral_comp_gibbs hw e (measurable_const (a := (1 : ℝ≥0∞)))
      have h4 : ∫⁻ u, J u ∂(Measure.pi fun _ ↦ area) ≠ ∞ := by
        intro h
        simp only [one_mul] at h3
        rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 htop), lintegral_one, gibbs,
          smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          smul_eq_mul] at h3
        exact absurd h3 (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) htop)
      rw [← lintegral_pi_chart a hs.ne' θ k] at h4
      have h5 : ∫⁻ z, J (ζ z) ∂(Measure.pi fun _ ↦ area) ≠ ∞ := fun h ↦ h4 <| by
        rw [show (∫⁻ z, J fun i ↦ chart a s θ (z i) ∂Measure.pi fun _ ↦ area) = ∞ from h,
          ENNReal.mul_top (by simpa using pow_pos hs _)]
      filter_upwards [ae_lt_top (hJm.comp hζm) h5] with z hz
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hz.ne
    · refine ae_of_all _ fun z ↦ ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hk), Nat.cast_zero, zero_mul]
      exact ENNReal.zero_ne_top
  have hm : Measurable fun z ↦ F z * J (ζ z) := hF.mul (hJm.comp hζm)
  rw [← lintegral_const_mul _ hm, ← lintegral_const_mul _ (hm.const_mul _),
    ← lintegral_const_mul _ ((hm.const_mul _).const_mul _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with z hz
  have h6 : (N.descFactorial k : ℝ≥0∞) * ENNReal.ofReal (s ^ (2 * k)) * (partition w N)⁻¹ *
      J (ζ z) ≠ ∞ := by
    rw [show (N.descFactorial k : ℝ≥0∞) * ENNReal.ofReal (s ^ (2 * k)) * (partition w N)⁻¹ *
      J (ζ z) = ENNReal.ofReal (s ^ (2 * k)) * (partition w N)⁻¹ *
        ((N.descFactorial k : ℝ≥0∞) * J (ζ z)) by ring]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 h0)) hz
  rw [show ENNReal.ofReal (kPoint w N a s θ k z) = (N.descFactorial k : ℝ≥0∞) *
    ENNReal.ofReal (s ^ (2 * k)) * (partition w N)⁻¹ * J (ζ z) from ENNReal.ofReal_toReal h6]
  ring

end AKMW.Processes

end
