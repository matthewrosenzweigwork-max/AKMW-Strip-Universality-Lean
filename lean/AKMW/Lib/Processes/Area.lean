module

public import AKMW.Defs.Area
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The measure `dA`

`dA` is an additive Haar measure on `ℂ`: it is sigma-finite and finite on bounded sets.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace AKMW.Processes

instance isAddHaarMeasure_area : area.IsAddHaarMeasure := by
  have h1 : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact Measure.IsAddHaarMeasure.smul volume h1 ENNReal.ofReal_ne_top

/-- Bounded sets have finite area. -/
theorem area_lt_top {E : Set ℂ} (hE : Bornology.IsBounded E) : area E < ∞ :=
  hE.measure_lt_top

/-- In `ℂ` the bounded sets are the sets with compact closure. -/
theorem isBounded_iff_isCompact_closure {E : Set ℂ} :
    Bornology.IsBounded E ↔ IsCompact (closure E) :=
  ⟨fun h ↦ h.isCompact_closure, fun h ↦ h.isBounded.subset subset_closure⟩

end AKMW.Processes

end
