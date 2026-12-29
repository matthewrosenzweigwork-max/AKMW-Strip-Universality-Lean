module

public import AKMW.Lib.Assembly.Main
public import AKMW.Lib.Geometry.Regular

/-!
# The regular boundary (paper 532-538)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

theorem isStripInterval_Iic : IsStripInterval (Iic 0) :=
  ⟨isClosed_Iic, ordConnected_Iic, by rw [interior_Iic]; exact nonempty_Iio⟩

/-- N19 (532-538): at a regular boundary point the limit is the one of the half plane; in the hard
case the `k`-point functions converge locally uniformly off the wall. -/
theorem regular_universality {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℂ} (hn : IsC1BoundaryPoint D p n)
    {θ : ℝ} (hθ : exp (θ * I) = n) (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) (fun _ ↦ p) (fun N ↦ scale (fieldLap Q p) N)
      (fun _ ↦ θ) (Kker (Iic 0) lamInf) {_z | lamInf ≠ ⊤} ∧
    ((∀ N, lam N = ⊤) → LocalLimit id (fun N ↦ weight Q σ D N ⊤) (fun _ ↦ p)
      (fun N ↦ scale (fieldLap Q p) N) (fun _ ↦ θ) (Kker (Iic 0) ⊤) {z | z.re ≠ 0}) := by
  obtain ⟨h1, h2⟩ := Geometry.regular_along hn hθ (b := fun _ ↦ p) (.of_forall fun _ ↦ hp)
    tendsto_const_nhds (s := fun N ↦ scale (fieldLap Q p) N)
    ((eventually_gt_atTop 0).mono fun N hN ↦ Limit.scale_pos hc hN) (tendsto_scale hc)
  refine ⟨local_area_universality_along (n := id) hset hp hc tendsto_id tendsto_const_nhds _
    isStripInterval_Iic h2 hpos hlam, fun _ ↦ ?_⟩
  have h3 : {z : ℂ | z.re ≠ 0} = (frontier (strip (Iic 0)))ᶜ := by
    have h4 : strip (Iic 0) = re ⁻¹' Iic 0 := rfl
    rw [h4, frontier_preimage_re, frontier_Iic]; rfl
  rw [h3]
  exact hard_local_limit_along (n := id) (hset.imp id And.left) hp hc tendsto_id
    tendsto_const_nhds _ isStripInterval_Iic h1

end AKMW.Assembly

end
