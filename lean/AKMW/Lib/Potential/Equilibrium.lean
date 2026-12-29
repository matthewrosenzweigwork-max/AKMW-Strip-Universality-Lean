module

public import AKMW.Lib.Potential.Existence
public import AKMW.Lib.Potential.Uniqueness

/-!
# The equilibrium measure (paper 195-200)

Existence and uniqueness of the minimizer of the weighted energy on the plane.
-/

open MeasureTheory Set

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal}

/-- The unrestricted problem has exactly one equilibrium measure. -/
theorem existsUnique_isEquilibrium (hQ : IsFreePotential Q) : ∃! σ, IsEquilibrium univ Q σ := by
  obtain ⟨σ, hσ⟩ := exists_isEquilibrium hQ
  exact ⟨σ, hσ, fun μ hμ ↦
    (isMinimizer_of_isEquilibrium hQ hμ).unique (isMinimizer_of_isEquilibrium hQ hσ)⟩

end AKMW.Potential

end
