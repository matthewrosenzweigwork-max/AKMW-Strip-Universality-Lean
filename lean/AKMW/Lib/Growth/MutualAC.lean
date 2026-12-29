module

public import AKMW.Lib.Limit.LimitPotential

/-!
# Mutual absolute continuity near `p` (paper 945-947)

Since `ΔQ > 0` near `p`, the measures `σ` and `1_D dA` have the same null sets there.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Growth

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- (945-947): `σ` and `1_D dA` are mutually absolutely continuous near `p`. -/
theorem mutually_absolutelyContinuous (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ σ.restrict U ≪ (area.restrict D).restrict U ∧
      (area.restrict D).restrict U ≪ σ.restrict U := by
  obtain ⟨U, hpU, hC, hpos, hd, -, -, -⟩ := Limit.densityNear_of_setting hset hp hc
  have hUm : MeasurableSet U := hC.1.measurableSet
  have hDU : MeasurableSet (D ∩ U) := (Limit.measurableSet_of_setting hset).inter hUm
  have h1 : (area.restrict D).restrict U = area.restrict (D ∩ U) := by
    rw [Measure.restrict_restrict hUm, inter_comm]
  refine ⟨U, hC.1, hpU, ?_, ?_⟩
  · rw [h1, hd]
    exact withDensity_absolutelyContinuous _ _
  · rw [h1, hd]
    refine withDensity_absolutelyContinuous' (Potential.IsC2On.aemeasurable_fieldLap hC) ?_
    filter_upwards [ae_restrict_mem hDU] with z hz
    exact (ENNReal.ofReal_pos.2 (hpos z hz.2)).ne'

end AKMW.Growth

end
