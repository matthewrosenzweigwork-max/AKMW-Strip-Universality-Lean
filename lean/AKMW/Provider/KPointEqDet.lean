module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.MeasureTheory.Measure.PointMeasure.Topology
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
public import TauCeti.Topology.JordanCurve.Basic
public import AKMW.Defs.Area
public import AKMW.Defs.DetK
public import AKMW.Defs.IsOrthonormalPoly
public import AKMW.Defs.KPoint
public import AKMW.Defs.LN
public import AKMW.Defs.MN
public import AKMW.Defs.ProcessLaw
public import AKMW.Lib.Processes.KPointDet

/-!
# Proof of `AKMW.kPoint_eq_det`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N31 (1613-1633) and O4: the explicit `k`-point function is the determinant, at every point,
and the rescaled process is determinantal with that kernel. -/
theorem kPoint_eq_det {w : ℂ → ℝ≥0∞} (hw : Measurable w) {N : ℕ} (hN : 1 ≤ N)
    (hfin : ∀ z, w z ≠ ⊤) {P : Fin N → Polynomial ℂ}
    (hP : IsOrthonormalPoly w N P) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    let K : ℂ → ℂ → ℂ := fun z v ↦
      (Real.sqrt ((MN Q w N a s θ z).toReal * (MN Q w N a s θ v).toReal) : ℂ) *
        LN Q N a s θ P z v
    (∀ (k : ℕ) (z : Fin k → ℂ), kPoint w N a s θ k z = detK K k z) ∧
      TauCeti.IsDeterminantal (processLaw w N a s θ) id K area :=
  ⟨fun k z ↦ AKMW.Processes.kPoint_eq_detK hw hfin hP Q a hs θ k z,
    AKMW.Processes.isDeterminantal_processLaw hw hfin hP Q a hs θ⟩

end AKMW.Provider

end
