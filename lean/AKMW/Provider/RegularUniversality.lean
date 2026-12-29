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
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsC1BoundaryPoint
public import AKMW.Defs.Kker
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.LocalLimit
public import AKMW.Defs.Scale
public import AKMW.Defs.Weight
import AKMW.Lib.Assembly.Regular

/-!
# Proof of `AKMW.regular_universality`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N19 (532-541): universality at a regular boundary point, for every regime. -/
theorem regular_universality {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℂ} (hn : IsC1BoundaryPoint D p n)
    {θ : ℝ} (hθ : exp (θ * I) = n) (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) (fun _ ↦ p) (fun N ↦ scale (fieldLap Q p) N)
      (fun _ ↦ θ) (Kker (Iic 0) lamInf) {_z | lamInf ≠ ⊤} ∧
    ((∀ N, lam N = ⊤) → LocalLimit id (fun N ↦ weight Q σ D N ⊤) (fun _ ↦ p)
      (fun N ↦ scale (fieldLap Q p) N) (fun _ ↦ θ) (Kker (Iic 0) ⊤) {z | z.re ≠ 0}) :=
  AKMW.Assembly.regular_universality hset hp hc hn hθ hpos hlam

end AKMW.Provider

end
