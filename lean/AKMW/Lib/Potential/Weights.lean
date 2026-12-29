module

public import AKMW.Lib.Potential.Droplet
public import AKMW.Defs.Weight

/-!
# The variational inequalities, bounds for `hatQ`, and the weights
(paper 451-452, 466-467, 863-894)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q V W : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}

/-- Both settings are minimization problems over `ℂ`, for a potential `P` that agrees with `Q` on
the droplet. -/
theorem exists_isMinimizer (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    ∃ P : ℂ → EReal, IsMinimizer P σ ∧ (∀ z, hatQ P σ z = hatQ Q σ z) ∧ ∀ᵐ z ∂σ, P z = Q z := by
  rcases hset with h | h
  · exact ⟨Q, h.isMinimizer, fun _ ↦ rfl, .of_forall fun _ ↦ rfl⟩
  · exact ⟨cutoff Q D, h.isMinimizer, hatQ_cutoff h.equilibrium.carried,
      ae_cutoff_eq h.equilibrium.carried⟩

/-- `e^{-N V}` is antitone in `V`. -/
theorem expWeight_le (N : ℕ) {z : ℂ} (h : V z ≤ W z) : expWeight W N z ≤ expWeight V N z := by
  rw [expWeight, expWeight, EReal.exp_le_exp_iff, EReal.neg_le_neg_iff]
  have h0 : (0 : EReal) ≤ (N : EReal) := by
    rw [← EReal.coe_coe_eq_natCast]; exact EReal.coe_nonneg.2 (Nat.cast_nonneg N)
  exact mul_le_mul_of_nonneg_left h h0

/-- For `Q̂ ≤ Q` with `Q̂` finite, `Q̂ ≤ Q^{(λ)}`. -/
theorem le_interp {lam : ℝ≥0∞} {z : ℂ} {r : ℝ} (hr : hatQ Q σ z = r) (h : hatQ Q σ z ≤ Q z) :
    hatQ Q σ z ≤ interp Q σ lam z := by
  have h1 : 0 ≤ Q z - hatQ Q σ z :=
    (EReal.sub_nonneg (.inr (by rw [hr]; exact EReal.coe_ne_top r))
      (.inr (by rw [hr]; exact EReal.coe_ne_bot r))).2 h
  exact le_add_of_nonneg_right (mul_nonneg (EReal.coe_ennreal_nonneg lam) h1)

/-- N14 (451-452, 863-886). -/
theorem variational (E : Set ℂ)
    (h : FreeSetting Q σ D ∧ E = univ ∨ LocalDroplet Q σ D ∧ E = D) :
    (∀ᵐ z ∂area.restrict E, hatQ Q σ z ≤ Q z) ∧ (∀ᵐ z ∂σ, hatQ Q σ z = Q z) ∧
    ∀ (N : ℕ) (lam : ℝ≥0∞), (E = univ ∨ lam = ⊤) →
      ∀ᵐ z ∂area, weight Q σ D N lam z ≤ expWeight (hatQ Q σ) N z := by
  obtain ⟨P, hP, hPQ, hae⟩ := exists_isMinimizer (h.imp And.left And.left)
  have hED : D ⊆ E ∧ MeasurableSet D := by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · refine ⟨subset_univ _, ?_⟩
      rw [h.droplet]; exact Measure.isClosed_support.measurableSet
    · exact ⟨subset_rfl, h.compact.isClosed.measurableSet⟩
  have h1 : ∀ᵐ z ∂area.restrict E, hatQ Q σ z ≤ Q z := by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [Measure.restrict_univ, ae_area_iff]
      exact h.isMinimizer.ae_hatQ_le
    · rw [ae_area_restrict_iff]
      filter_upwards [ae_restrict_mem h.compact.isClosed.measurableSet,
        ae_restrict_of_ae h.isMinimizer.ae_hatQ_le] with z h2 h3
      rwa [hatQ_cutoff h.equilibrium.carried, cutoff_of_mem h2] at h3
  refine ⟨h1, ?_, fun N lam hl ↦ ?_⟩
  · filter_upwards [hP.ae_hatQ_eq, hae] with z h2 h3
    rw [← hPQ, h2, h3]
  · by_cases hlam : lam = ⊤
    · have h2 := (ae_restrict_iff' hED.2).1 (ae_restrict_of_ae_restrict_of_subset hED.1 h1)
      filter_upwards [h2] with z h3
      rw [weight, ite_eq_left hlam]
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]; exact expWeight_le N (h3 hz)
      · rw [indicator_of_notMem hz]; exact zero_le
    · rw [hl.resolve_right hlam, Measure.restrict_univ] at h1
      filter_upwards [h1] with z h2
      rw [weight, ite_eq_right hlam]
      exact expWeight_le N (le_interp ((hPQ z).symm.trans (hP.hatQ_eq z)) h2)

/-- N37 (466-467): `λ_N = 1` is free confinement. -/
theorem weight_one (hset : FreeSetting Q σ D) (N : ℕ) : weight Q σ D N 1 = expWeight Q N := by
  have h1 : interp Q σ 1 = Q := by
    funext z
    rw [interp, hset.isMinimizer.hatQ_eq z, EReal.coe_ennreal_one, one_mul, add_comm,
      EReal.sub_add_cancel]
  rw [weight, ite_eq_right ENNReal.one_ne_top, h1]

/-- The measure of a local droplet has bounded density on the whole plane. -/
theorem _root_.AKMW.LocalDroplet.exists_le (h : LocalDroplet Q σ D) :
    ∃ C : ℝ≥0, σ ≤ C • volume := by
  obtain ⟨U, hDU, hC⟩ := h.smooth
  obtain ⟨C, hCσ⟩ := exists_restrict_le_of_density hC (h.restrict_eq hC.1) h.compact hDU
  have h1 : ∀ᵐ z ∂σ, z ∈ D := mem_ae_iff.2 h.equilibrium.carried
  rw [Measure.restrict_eq_self_of_ae_mem h1] at hCσ
  exact ⟨C, hCσ⟩

/-- N26 (888-894) and O6. -/
theorem hatQ_bounds (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    (∃ m : ℝ, ∀ z, (m : EReal) ≤ hatQ Q σ z) ∧
    (∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, hatQ Q σ z ≤ M) ∧
    (∀ z, Integrable (fun w ↦ Real.log ‖z - w‖) σ) ∧
    (∃ c : ℝ, ∀ z, hatQ Q σ z = ((c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ : ℝ) : EReal)) ∧
    (FreeSetting Q σ D → (∀ z ∈ D, Q z ≤ hatQ Q σ z) ∧
      ∀ᵐ z ∂area.restrict D, hatQ Q σ z = Q z) ∧
    (LocalDroplet Q σ D → Continuous fun z ↦ (hatQ Q σ z).toReal) := by
  obtain ⟨P, hP, hPQ, -⟩ := exists_isMinimizer hset
  have he : ∀ z, hatQ Q σ z = (realHat P σ z : EReal) := fun z ↦ by rw [← hPQ, hP.hatQ_eq]
  refine ⟨?_, fun K hK ↦ ?_, hP.integrable_log, ⟨potConst P σ, he⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hP.exists_le_realHat
    exact ⟨m, fun z ↦ by rw [he]; exact EReal.coe_le_coe_iff.2 (hm z)⟩
  · obtain ⟨C, hC⟩ := hP.exists_realHat_le
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨C + 2 * M, fun z hz ↦ ?_⟩
    rw [he, EReal.coe_le_coe_iff]
    linarith [hC z, hM z hz]
  · have h1 : ∀ z ∈ D, Q z ≤ hatQ Q σ z := fun z hz ↦
      h.isMinimizer.le_hatQ (h.droplet ▸ hz)
    refine ⟨h1, ?_⟩
    have hD : MeasurableSet D := by
      rw [h.droplet]; exact Measure.isClosed_support.measurableSet
    rw [ae_area_restrict_iff]
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae h.isMinimizer.ae_hatQ_le] with z h2 h3
    exact le_antisymm h3 (h1 z h2)
  · obtain ⟨C, hC⟩ := h.exists_le
    have h1 : (fun z ↦ (hatQ Q σ z).toReal) = realHat P σ := funext fun z ↦ by
      rw [he, EReal.toReal_coe]
    rw [h1, ← continuousOn_univ]
    exact hP.continuousOn_realHat isOpen_univ (by rwa [Measure.restrict_univ])

end AKMW.Potential

end
