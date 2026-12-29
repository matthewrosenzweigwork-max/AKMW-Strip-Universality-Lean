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
public import AKMW.Defs.Area
public import AKMW.Defs.ConvergesInLaw
public import AKMW.Defs.ConvergesL1Loc
public import AKMW.Defs.ConvergesLocallyInTV
public import AKMW.Defs.DetK
public import AKMW.Defs.KPoint
public import AKMW.Defs.ProcessLaw

/-!
# `AKMW.LocalLimit`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- The conclusion shared by the limit theorems (231-240, 512-522): there is a determinantal process
with kernel `K`; the rescaled processes for the weights `w j` with `n j` particles, centers `a j`,
scales `s j` and angles `θ j` converge to it in law and in total variation on every bounded Borel
set; all `k`-point functions converge in `L¹_loc(ℂ^k)`, and locally uniformly on `U^k`
(`U = ∅` claims no uniform convergence). -/
def LocalLimit (n : ℕ → ℕ) (w : ℕ → ℂ → ℝ≥0∞) (a : ℕ → ℂ) (s θ : ℕ → ℝ) (K : ℂ → ℂ → ℂ)
    (U : Set ℂ) : Prop :=
  ∃ P : Measure (TauCeti.PointMeasure ℂ), TauCeti.IsDeterminantal P id K area ∧
    ConvergesInLaw (fun j ↦ processLaw (w j) (n j) (a j) (s j) (θ j)) P ∧
    ConvergesLocallyInTV (fun j ↦ processLaw (w j) (n j) (a j) (s j) (θ j)) P ∧
    ∀ k : ℕ, 1 ≤ k →
      ConvergesL1Loc (fun j ↦ kPoint (w j) (n j) (a j) (s j) (θ j) k) (detK K k) ∧
      TendstoLocallyUniformlyOn (fun j ↦ kPoint (w j) (n j) (a j) (s j) (θ j) k) (detK K k)
        atTop {z | ∀ i, z i ∈ U}

end AKMW

end
