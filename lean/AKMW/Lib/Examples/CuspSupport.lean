module

public import AKMW.Lib.Examples.Cusp
public import AKMW.Lib.Examples.CuspMap

/-!
# The hypotheses on a cusp are satisfiable

The deltoid droplet has `p = 3/2` on its boundary and in the support of its measure.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

/-- The hypotheses on a conformal cusp are satisfiable for local droplets. -/
theorem exists_localDroplet_cusp :
    ∃ (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (p : ℂ), LocalDroplet Q σ D ∧
      IsConformalCusp D p ∧ p ∈ frontier D ∧ p ∈ σ.support ∧ 0 < fieldLap Q p ∧
      ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasOneBranch D p I fm fp y₀ := by
  refine ⟨_, _, _, _, localDroplet_cusp, isConformalCusp_deltoid, tip_mem_frontier, ?_, ?_,
    _, _, _, hasOneBranch_deltoid⟩
  · rw [support_cusp deltoid_subset_closure_interior]
    exact tip_mem
  · rw [fieldLap_cuspQ]; norm_num

end AKMW.Examples

end
