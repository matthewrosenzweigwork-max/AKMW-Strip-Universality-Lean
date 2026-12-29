module

public import AKMW.Lib.Potential.FiniteParts
public import AKMW.Defs.IsFreePotential
public import AKMW.Defs.LocalDroplet

/-!
# Both parts of the energy (O2)

The two finiteness statements for the unrestricted problem and for local droplets.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}

/-- Where `Q` is `C²` its real part is continuous. -/
theorem IsC2On.continuousOn_toReal {U : Set ℂ} (h : IsC2On Q U) :
    ContinuousOn (fun z ↦ (Q z).toReal) U := h.2.2.continuousOn

/-- Where `Q` is `C²` it is the coercion of its real part. -/
theorem IsC2On.coe_toReal {U : Set ℂ} (h : IsC2On Q U) {z : ℂ} (hz : z ∈ U) :
    ((Q z).toReal : EReal) = Q z := EReal.coe_toReal (h.2.1 z hz).1 (h.2.1 z hz).2

/-- Where `Q` is `C²` it is continuous as an extended real function. -/
theorem IsC2On.continuousOn {U : Set ℂ} (h : IsC2On Q U) : ContinuousOn Q U :=
  (continuous_coe_real_ereal.comp_continuousOn (IsC2On.continuousOn_toReal h)).congr
    fun _ hz ↦ (IsC2On.coe_toReal h hz).symm

/-- On a compact subset of a region where `Q` is `C²`, `Q` is bounded. -/
theorem IsC2On.exists_bounds {U K : Set ℂ} (h : IsC2On Q U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ m : ℝ, ∀ z ∈ K, ((-m : ℝ) : EReal) ≤ Q z ∧ Q z ≤ m := by
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn ((IsC2On.continuousOn_toReal h).mono hKU)
  refine ⟨m, fun z hz ↦ ?_⟩
  have h1 := abs_le.1 (Real.norm_eq_abs _ ▸ hm z hz)
  rw [← IsC2On.coe_toReal h (hKU hz)]
  exact ⟨EReal.coe_le_coe_iff.2 h1.1, EReal.coe_le_coe_iff.2 h1.2⟩

/-- O2 for a potential that is bounded below almost everywhere. -/
theorem energy_parts {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : IsCompact μ.support) {m : ℝ}
    (h : ∀ᵐ z ∂μ, (m : EReal) ≤ Q z) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ := by
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le hμ
  exact ⟨neg_part_ne_top_of_le h, elog_pos_part_ne_top hR hR⟩

/-- O2 for the unrestricted problem. -/
theorem energy_parts_free (hQ : IsFreePotential Q) {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ := by
  obtain ⟨m, hm⟩ := exists_lower_bound hQ.lsc hQ.ne_bot hμ
  exact energy_parts hμ ((ae_mem_support μ).mono hm)

/-- O2 for a local droplet. -/
theorem energy_parts_local (h : LocalDroplet Q σ D) {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (hD : μ Dᶜ = 0) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ := by
  obtain ⟨U, hU, hC⟩ := h.smooth
  obtain ⟨m, hm⟩ := IsC2On.exists_bounds hC h.compact hU
  have h1 : ∀ᵐ z ∂μ, z ∈ D := mem_ae_iff.2 hD
  exact energy_parts hμ (h1.mono fun z hz ↦ (hm z hz).1)

end AKMW.Potential

end
