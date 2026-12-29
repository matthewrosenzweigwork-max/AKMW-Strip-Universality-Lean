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
public import AKMW.Defs.ExtBnK
public import AKMW.Defs.Kfree
import AKMW.Lib.Fourier.ExtFree

/-!
# Proof of `AKMW.External.byunNoda_kernel`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate
open AKMW.External

public section

namespace AKMW.Provider.External

/-- 300-302: the bulk kernel of Byun–Noda is exactly `K_T^f`, `T = a`, after rotation by `π/2`. -/
theorem byunNoda_kernel (T : ℝ) (z w : ℂ) : bnK T (I * z) (I * w) = Kfree T z w :=
  Fourier.byunNoda_kernel T z w

end AKMW.Provider.External

end
