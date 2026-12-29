module

public import AKMW.Lib.Fourier.StripKernel
public import AKMW.Lib.Processes.KkerUnique
public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate

/-!
# Translation invariance of the limiting process (58-60, 270-271)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {T : ℝ}

theorem measurePreserving_add_area (v : ℂ) : MeasurePreserving (fun z : ℂ ↦ z + v) area area := by
  have h := measurePreserving_add_right (volume : Measure ℂ) v
  exact ⟨h.measurable, by rw [area, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]⟩

/-- The law of a determinantal process is transported by a translation under which the kernel
determinants are invariant. -/
theorem isDeterminantal_map_vadd {K : ℂ → ℂ → ℂ} {P : Measure (TauCeti.PointMeasure ℂ)}
    (hP : TauCeti.IsDeterminantal P id K area) (v : ℂ)
    (hK : ∀ (k : ℕ) (z : Fin k → ℂ), ((Matrix.of K).submatrix (fun i ↦ z i + v)
      (fun i ↦ z i + v)).det = ((Matrix.of K).submatrix z z).det) :
    TauCeti.IsDeterminantal (P.map fun ξ ↦ v +ᵥ ξ) id K area where
  measurable := measurable_id
  measurable_kernel := hP.measurable_kernel
  ae_det_nonneg := hP.ae_det_nonneg
  lintegral_factorialCountMoment {m n} B c hB hBc hd := by
    have hτ : Measurable fun ξ : TauCeti.PointMeasure ℂ ↦ v +ᵥ ξ := measurable_const_vadd v
    have hinj : Function.Injective fun z : ℂ ↦ z + v := add_left_injective v
    have he : MeasurableEmbedding fun z : ℂ ↦ z + v := (Homeomorph.addRight v).measurableEmbedding
    have hB' (j : Fin m) : MeasurableSet ((fun z : ℂ ↦ z + v) '' B j) :=
      he.measurableSet_image.2 (hB j)
    have hBc' (j : Fin m) : IsCompact (closure ((fun z : ℂ ↦ z + v) '' B j)) := by
      have := (Homeomorph.addRight v).image_closure (B j)
      simp only [Homeomorph.coe_addRight] at this
      rw [← this]
      exact (hBc j).image (by fun_prop)
    have hd' : Pairwise (Function.onFun Disjoint fun j ↦ (fun z : ℂ ↦ z + v) '' B j) :=
      fun i j hij ↦ (disjoint_image_iff hinj).2 (hd hij)
    have hfm (B : Fin m → Set ℂ) (hB : ∀ j, MeasurableSet (B j)) :
        Measurable fun ξ : TauCeti.PointMeasure ℂ ↦ ξ.factorialCountMoment B c := by
      simp only [TauCeti.PointMeasure.factorialCountMoment_def]
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      exact (measurable_of_countable fun k : ℕ∞ ↦ ((k.toNat.descFactorial _ : ℕ) : ℝ≥0∞)).comp
        (TauCeti.PointMeasure.measurable_count (hB j))
    have h1 := hP.lintegral_factorialCountMoment _ c hB' hBc' hd'
    simp only [id] at h1 ⊢
    rw [lintegral_map (hfm B hB) hτ]
    have h2 (ξ : TauCeti.PointMeasure ℂ) : (v +ᵥ ξ).factorialCountMoment B c =
        ξ.factorialCountMoment (fun j ↦ (fun z : ℂ ↦ z + v) '' B j) c := by
      simp only [TauCeti.PointMeasure.factorialCountMoment_def, TauCeti.PointMeasure.count_vadd]
    simp only [h2]
    rw [h1]
    have hmp : MeasurePreserving (fun (z : Fin n → ℂ) i ↦ z i + v)
        (Measure.pi fun _ ↦ area) (Measure.pi fun _ ↦ area) :=
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_area v
    have hemb : MeasurableEmbedding fun (z : Fin n → ℂ) i ↦ z i + v :=
      (Homeomorph.addRight fun _ : Fin n ↦ v).measurableEmbedding
    have hset : (univ.pi fun i ↦ (fun z : ℂ ↦ z + v) '' B (c i)) =
        (fun (z : Fin n → ℂ) i ↦ z i + v) '' univ.pi fun i ↦ B (c i) := by
      ext z
      simp only [mem_univ_pi, mem_image]
      constructor
      · intro h
        choose y hy hyz using h
        exact ⟨y, hy, funext hyz⟩
      · rintro ⟨y, hy, rfl⟩ i
        exact ⟨y i, hy i, rfl⟩
    rw [hset, ← hmp.setLIntegral_comp_emb hemb]
    simp only [hK]

theorem process_translate (hT : 0 < T) {K : ℂ → ℂ → ℂ} (hK : K = Kfree T ∨ K = Khard T)
    {P : Measure (TauCeti.PointMeasure ℂ)} (hP : TauCeti.IsDeterminantal P id K area) (h : ℝ) :
    P.map (fun ξ ↦ (I * h : ℂ) +ᵥ ξ) = P := by
  have h1 := isDeterminantal_map_vadd hP (I * h) fun _ z ↦ det_translate hK h z
  have hS := isStripInterval_Icc (show -T < T by linarith)
  rcases hK with rfl | rfl
  · rw [← Kker_strip_one hT] at hP h1
    exact Processes.process_unique hS 1 h1 hP
  · rw [← Kker_strip_top hT] at hP h1
    exact Processes.process_unique hS ⊤ h1 hP

end AKMW.Fourier

end
