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
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Defs.ExtAmeurF
public import AKMW.Defs.Kfree
import AKMW.Lib.Fourier.ExtFree

/-!
# Proof of `AKMW.External.ameurByun_freeOnePoint`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate
open AKMW.External

public section

namespace AKMW.Provider.External

/-- The free one-point function of Ameur–Byun, `R(ζ) = F(2 Im ζ)`, after rotation by `π/2`
(296-300, 327-329; their Theorems 1.4, 1.7, 1.9). -/
theorem ameurByun_freeOnePoint (T : ℝ) (z : ℂ) :
    Kfree T z z = ameurF T ((2 * (I * z).im : ℝ) : ℂ) :=
  Fourier.ameurByun_freeOnePoint T z

end AKMW.Provider.External

end
