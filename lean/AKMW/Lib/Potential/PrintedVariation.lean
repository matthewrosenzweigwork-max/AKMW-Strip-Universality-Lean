module

public import AKMW.Lib.Potential.Reduction
public import AKMW.Lib.Potential.Uniqueness
public import AKMW.Defs.LocalDroplet
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The derivative of the energy along a segment (paper 873-878)

For a competitor `ν` of finite energy, `t ↦ 𝓔_Q((1 - t) σ + t ν)` has at `t = 0+` the derivative
`∫ (Q - 2 ∫ log |z - w| dσ(w)) d(ν - σ)(z) = ∫ (Q - Q̂) dν`, and this is nonnegative.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ ν : Measure ℂ} {D : Set ℂ}

/-- The segment from `σ` to `ν`. -/
@[expose] noncomputable def segment (σ ν : Measure ℂ) (t : ℝ) : Measure ℂ :=
  ENNReal.ofReal (1 - t) • σ + ENNReal.ofReal t • ν

/-- The display 874-877 for a minimizer on the plane, with integrals over `ℂ`. -/
theorem IsMinimizer.energy_derivative (h : IsMinimizer Q σ) [IsProbabilityMeasure ν]
    (hν : FiniteEnergy Q ν) :
    (∀ t ∈ Icc (0 : ℝ) 1, energy Q (segment σ ν t) ≠ ⊤ ∧ energy Q (segment σ ν t) ≠ ⊥) ∧
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod ν) ∧
    Integrable (fun z ↦ (Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ν ∧
    Integrable (fun z ↦ (Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) σ ∧
    HasDerivWithinAt (fun t ↦ (energy Q (segment σ ν t)).toReal)
      (∫ z, ((Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂ν -
        ∫ z, ((Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂σ) (Ici 0) 0 ∧
    ∫ z, ((Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂ν -
        ∫ z, ((Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂σ =
      ∫ z, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν ∧
    0 ≤ ∫ z, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν := by
  have := h.prob
  have hσ := h.finiteEnergy
  have hx' := h.integrable_log_prod hν.compact
  have hx := integrable_log_prod_swap hx'
  set a : ℝ := ∫ z, (Q z).toReal ∂σ with ha
  set b : ℝ := ∫ z, (Q z).toReal ∂ν with hb
  set I₁ : ℝ := ∫ x, Real.log ‖x.1 - x.2‖ ∂σ.prod σ with hI₁
  set I₂ : ℝ := ∫ x, Real.log ‖x.1 - x.2‖ ∂σ.prod ν with hI₂
  set I₃ : ℝ := ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod ν with hI₃
  have jν : Integrable (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) ν := hx'.integral_prod_left
  have jσ : Integrable (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) σ := hσ.intLog.integral_prod_left
  have fν : ∫ z, (∫ w, Real.log ‖z - w‖ ∂σ) ∂ν = I₂ := by
    rw [hI₂, ← integral_log_prod_swap σ ν, integral_prod _ hx']
  have fσ : ∫ z, (∫ w, Real.log ‖z - w‖ ∂σ) ∂σ = I₁ := by
    rw [hI₁, integral_prod _ hσ.intLog]
  have eν : ∫ z, ((Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂ν = b - 2 * I₂ := by
    rw [integral_sub hν.intQ (jν.const_mul 2), integral_const_mul, fν]
  have eσ : ∫ z, ((Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ∂σ = a - 2 * I₁ := by
    rw [integral_sub hσ.intQ (jσ.const_mul 2), integral_const_mul, fσ]
  have hval : ∫ z, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν = b - (a - 2 * I₁ + 2 * I₂) := by
    have h1 : ∀ z, (hatQ Q σ z).toReal = (a - 2 * I₁) + 2 * ∫ w, Real.log ‖z - w‖ ∂σ := fun z ↦ by
      rw [h.toReal_hatQ, realHat, potConst]
    simp only [h1]
    have h2 : Integrable (fun z ↦ (a - 2 * I₁) + 2 * ∫ w, Real.log ‖z - w‖ ∂σ) ν :=
      (integrable_const _).add (jν.const_mul 2)
    rw [integral_sub hν.intQ h2, integral_add (integrable_const _) (jν.const_mul 2),
      integral_const_mul, fν, integral_const, probReal_univ, one_smul]
  have henergy : ∀ t ∈ Icc (0 : ℝ) 1, energy Q (segment σ ν t) =
      ((a - I₁ + (b - a + 2 * I₁ - 2 * I₂) * t + (2 * I₂ - I₁ - I₃) * t ^ 2 : ℝ) : EReal) := by
    intro t ht
    rw [segment, (energy_convex hσ hν hx (sub_nonneg.2 ht.2) ht.1).2, EReal.coe_eq_coe_iff]
    ring
  refine ⟨fun t ht ↦ ?_, hx, hν.intQ.sub (jν.const_mul 2), hσ.intQ.sub (jσ.const_mul 2), ?_, ?_, ?_⟩
  · rw [henergy t ht]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · rw [eν, eσ]
    have h1 : HasDerivAt (fun t : ℝ ↦ a - I₁ + (b - a + 2 * I₁ - 2 * I₂) * t +
        (2 * I₂ - I₁ - I₃) * t ^ 2) (b - 2 * I₂ - (a - 2 * I₁)) 0 := by
      have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul (b - a + 2 * I₁ - 2 * I₂)).const_add (a - I₁)
      have h3 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * I₂ - I₁ - I₃)
      refine (h2.add h3).congr_deriv ?_
      norm_num
      ring
    have h4 : ∀ t ∈ Icc (0 : ℝ) 1, (energy Q (segment σ ν t)).toReal =
        a - I₁ + (b - a + 2 * I₁ - 2 * I₂) * t + (2 * I₂ - I₁ - I₃) * t ^ 2 := fun t ht ↦ by
      rw [henergy t ht, EReal.toReal_coe]
    exact h1.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhdsGE one_pos) h4) (h4 0 ⟨le_rfl, zero_le_one⟩)
  · rw [eν, eσ, hval]
    ring
  · rw [hval]
    have h5 := first_variation h.le hσ hν hx
    rw [potConst] at h5
    linarith

/-- Lines 873-878. Let `E = ℂ` in the unrestricted problem and `E = D` for a local droplet, and let
`ν` be a compactly supported probability measure on `E` with finite energy. (The cross term is then
finite too: this is the second conclusion.) The energy of `(1 - t) σ + t ν` is finite for
`0 ≤ t ≤ 1`, its derivative at `t = 0+` is `∫_E (Q(z) - 2 ∫_E log |z - w| dσ(w)) d(ν - σ)(z)`,
which equals `∫_E (Q - Q̂) dν`, and it is nonnegative. -/
theorem energy_derivative {E : Set ℂ}
    (hset : (FreeSetting Q σ D ∧ E = univ) ∨ (LocalDroplet Q σ D ∧ E = D))
    (hp : IsProbabilityMeasure ν) (hc : IsCompact ν.support) (hE : ν Eᶜ = 0)
    (hf : energy Q ν ≠ ⊤) :
    (∀ t ∈ Icc (0 : ℝ) 1, energy Q (segment σ ν t) ≠ ⊤ ∧ energy Q (segment σ ν t) ≠ ⊥) ∧
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod ν) ∧
    (∀ᵐ z ∂ν, Q z = ((Q z).toReal : EReal)) ∧
    IntegrableOn (fun z ↦ (Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) E ν ∧
    IntegrableOn (fun z ↦ (Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) E σ ∧
    HasDerivWithinAt (fun t ↦ (energy Q (segment σ ν t)).toReal)
      (∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂ν -
        ∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂σ) (Ici 0) 0 ∧
    ∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂ν -
        ∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂σ =
      ∫ z in E, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν ∧
    0 ≤ ∫ z in E, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν := by
  obtain ⟨P, hP, hσE, hPE, hPh⟩ : ∃ P : ℂ → EReal, IsMinimizer P σ ∧ σ Eᶜ = 0 ∧
      (∀ μ : Measure ℂ, μ Eᶜ = 0 → P =ᵐ[μ] Q ∧ energy P μ = energy Q μ) ∧
      ∀ z, hatQ P σ z = hatQ Q σ z := by
    rcases hset with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨Q, h.isMinimizer, by simp, fun _ _ ↦ ⟨.rfl, rfl⟩, fun _ ↦ rfl⟩
    · exact ⟨cutoff Q E, h.isMinimizer, h.equilibrium.carried,
        fun μ hμ ↦ ⟨ae_cutoff_eq hμ, energy_cutoff hμ⟩, hatQ_cutoff h.equilibrium.carried⟩
  have hrν : ν.restrict E = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hE)
  have hrσ : σ.restrict E = σ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσE)
  have hseg : ∀ t, energy P (segment σ ν t) = energy Q (segment σ ν t) := fun t ↦
    (hPE _ (by simp [segment, hE, hσE])).2
  obtain ⟨m, hm⟩ := exists_lower_bound hP.lsc hP.ne_bot hc
  have hfν : FiniteEnergy P ν := finiteEnergy_of_ne_top hP.lsc.measurable.aemeasurable hc
    ((ae_mem_support ν).mono hm) (by rwa [(hPE ν hE).2])
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP.energy_derivative hfν
  have c1 : (fun z ↦ (P z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) =ᵐ[ν]
      fun z ↦ (Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ :=
    (hPE ν hE).1.mono fun z hz ↦ by simp only [hz]
  have c2 : (fun z ↦ (P z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ) =ᵐ[σ]
      fun z ↦ (Q z).toReal - 2 * ∫ w, Real.log ‖z - w‖ ∂σ :=
    (hPE σ hσE).1.mono fun z hz ↦ by simp only [hz]
  have c3 : (fun z ↦ (P z).toReal - (hatQ P σ z).toReal) =ᵐ[ν]
      fun z ↦ (Q z).toReal - (hatQ Q σ z).toReal :=
    (hPE ν hE).1.mono fun z hz ↦ by simp only [hz, hPh]
  simp only [hseg] at h1 h5
  rw [integral_congr_ae c1, integral_congr_ae c2] at h5 h6
  rw [integral_congr_ae c3] at h6 h7
  simp only [IntegrableOn, hrν, hrσ]
  exact ⟨h1, h2, by filter_upwards [hfν.aeQ, (hPE ν hE).1] with z hz hz'; rwa [hz'] at hz,
    h3.congr c1, h4.congr c2, h5, h6, h7⟩

end AKMW.Potential

end
