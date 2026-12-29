module

public import AKMW.Lib.Limit.Along
public import AKMW.Lib.Potential.Density
public import AKMW.Lib.Potential.Droplet
public import AKMW.Lib.Potential.Weights

/-!
# Lemma L3 (972-1074): the inputs from potential theory are discharged
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Lemma L2 near `p`, from `AKMW/Lib/Potential`. -/
theorem densityNear_of_setting (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) : DensityNear Q σ D p := by
  obtain ⟨U, h1, h2, h3, h4, h5, h6, h7, -⟩ := Potential.density_near_point hset hp hc
  exact ⟨U, h1, h2, h3, h4, h5, h6, h7⟩

/-- `Q̂ ≤ Q` a.e. in the unrestricted problem, from `AKMW/Lib/Potential`. -/
theorem ae_hatQ_le_of_free (h : FreeSetting Q σ D) : ∀ᵐ z ∂area, hatQ Q σ z ≤ Q z := by
  have := (Potential.variational univ (Or.inl ⟨h, rfl⟩)).1
  rwa [Measure.restrict_univ] at this

/-- L3, `lem:limit` (972-981), along particle numbers `n j → ∞`. -/
theorem limit_potential_along {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    TendstoLocallyUniformly
      (fun j ↦ PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)) (PsiLim S) atTop ∧
    (∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal -
        mLim S lamInf z‖ₑ ∂area) atTop (𝓝 0)) ∧
    (∀ C : Set ℂ, IsCompact C → (∀ᶠ j in atTop, IntegrableOn (fun z ↦
      (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal)
        C area) ∧ IntegrableOn (mLim S lamInf) C area) ∧
    (lamInf ≠ ⊤ → TendstoLocallyUniformly (fun j z ↦
      (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal)
      (mLim S lamInf) atTop) ∧
    ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z ≤
        ENNReal.ofReal B :=
  limit_potential_of_density hset (densityNear_of_setting (hset.imp id And.left) hp hc)
    ae_hatQ_le_of_free hc hn ha θ hS harea hlam

end AKMW.Limit

end
