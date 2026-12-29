module

public import AKMW.Lib.Processes.JanossyTV
public import AKMW.Lib.Processes.Glue
public import AKMW.Defs.ConvergesLocallyInTV
public import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Consistency of the window laws, and the process they define (paper 1676-1677)

The limit Janossy densities define a law on the configurations in every bounded window
(1671-1674). These laws are consistent under restriction by passage to the limit. Exhausting `ℂ` by
discs, they define a locally finite point process, and only one. The limit law constructed in
`LimitLaw.lean` is not used.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

variable {P : ℕ → Measure (PointMeasure ℂ)} {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ}
  {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E F : Set ℂ} {Q Q' : Measure (PointMeasure ℂ)}

/-- `Q` is the law on the configurations in `E` defined by the Janossy densities `j_k` of the
correlation densities `r` (1671-1673): the probability of an event `A` is
`∑_k (1/k!) ∫_{E^k} 1_A j_k`. -/
structure IsWindowLaw (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ)
    (Q : Measure (PointMeasure ℂ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  hasSum (A : Set (PointMeasure ℂ)) (hA : MeasurableSet A) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ *
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z
        ∂windowMeasure E k) (Q.real A)

/-- The window law is determined by the densities and the window. -/
theorem IsWindowLaw.unique (h : IsWindowLaw r E Q) (h' : IsWindowLaw r E Q') : Q = Q' := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine Measure.ext fun A hA ↦ ?_
  have h1 := (h.hasSum A hA).unique (h'.hasSum A hA)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h1

/-- Source 1671-1674: every bounded window has a window law. -/
theorem DensityLimit.exists_isWindowLaw (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) : ∃ Q, IsWindowLaw r E Q := by
  obtain ⟨Q, h1, h2, -, -⟩ := h.exists_janossy_law hE hEb
  exact ⟨Q, h1, h2⟩

/-- Source 1673-1674: the laws of the approximating configurations in `E` converge to the window law
in total variation. -/
theorem DensityLimit.tendsto_isWindowLaw (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hQ : IsWindowLaw r E Q) :
    Tendsto (fun j ↦ etvDist ((P j).map fun ξ ↦ ξ.restrict E) Q) atTop (𝓝 0) := by
  obtain ⟨Q', h1, h2, -, h4⟩ := h.exists_janossy_law hE hEb
  rwa [hQ.unique ⟨h1, h2⟩]

theorem map_restrict_map_restrict (μ : Measure (PointMeasure ℂ)) (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hEF : E ⊆ F) :
    (μ.map fun ξ ↦ ξ.restrict F).map (fun ξ ↦ ξ.restrict E) = μ.map fun ξ ↦ ξ.restrict E := by
  rw [Measure.map_map (PointMeasure.measurable_restrict hE) (PointMeasure.measurable_restrict hF)]
  congr 1
  funext ξ
  rw [comp_apply, PointMeasure.restrict_restrict _ hE, inter_eq_left.2 hEF]

/-- Passage to the limit: if the laws in `F` converge to `Q'` and the laws in `E ⊆ F` converge to
`Q`, both in total variation, then `Q` is the restriction of `Q'` to `E`. -/
theorem map_restrict_eq_of_tendsto [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : E ⊆ F)
    (h' : Tendsto (fun j ↦ etvDist ((P j).map fun ξ ↦ ξ.restrict F) Q') atTop (𝓝 0))
    (h : Tendsto (fun j ↦ etvDist ((P j).map fun ξ ↦ ξ.restrict E) Q) atTop (𝓝 0)) :
    Q'.map (fun ξ ↦ ξ.restrict E) = Q := by
  have h1 (j : ℕ) : etvDist (Q'.map fun ξ ↦ ξ.restrict E) Q ≤
      etvDist ((P j).map fun ξ ↦ ξ.restrict F) Q' +
        etvDist ((P j).map fun ξ ↦ ξ.restrict E) Q := by
    refine (etvDist_triangle _ ((P j).map fun ξ ↦ ξ.restrict E) _).trans ?_
    gcongr
    rw [etvDist_comm, ← map_restrict_map_restrict (P j) hE hF hEF]
    exact etvDist_map_le _ _ (PointMeasure.measurable_restrict hE)
  have h2 := h'.add h
  rw [add_zero] at h2
  exact etvDist_eq_zero_iff.1 (le_antisymm (ge_of_tendsto' h2 h1) zero_le)

/-- **Source 1676, consistency.** For bounded Borel sets `E ⊆ F` the window law on `E` is the
restriction to `E` of the window law on `F`, by passage to the limit. -/
theorem DensityLimit.map_restrict_windowLaw (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hFb : Bornology.IsBounded F) (hEF : E ⊆ F)
    (hQ : IsWindowLaw r E Q) (hQ' : IsWindowLaw r F Q') :
    Q'.map (fun ξ ↦ ξ.restrict E) = Q := by
  have := hQ.isProbabilityMeasure
  have := hQ'.isProbabilityMeasure
  exact map_restrict_eq_of_tendsto hE hF hEF (h.tendsto_isWindowLaw hF hFb hQ')
    (h.tendsto_isWindowLaw hE (hFb.subset hEF) hQ)

/-! ### Exhaustion by discs -/

/-- The closed disc of radius `n` with center `0`. -/
abbrev closedDisc (n : ℕ) : Set ℂ := Metric.closedBall 0 n

theorem measurableSet_closedDisc (n : ℕ) : MeasurableSet (closedDisc n) :=
  Metric.isClosed_closedBall.measurableSet

theorem closedDisc_mono : Monotone closedDisc := fun _ _ h ↦
  Metric.closedBall_subset_closedBall (by exact_mod_cast h)

theorem exists_subset_closedDisc {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ n, K ⊆ closedDisc n := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, hR.trans (Metric.closedBall_subset_closedBall hn)⟩

/-- A map into the locally finite configurations is measurable if its restrictions to the discs
are. -/
theorem measurable_of_restrict_closedDisc {α : Type*} [MeasurableSpace α] {f : α → PointMeasure ℂ}
    (h : ∀ n, Measurable fun a ↦ (f a).restrict (closedDisc n)) : Measurable f := by
  refine PointMeasure.measurable_iff.2 (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  have h2 : (fun a ↦ (f a : Measure ℂ) A) =
      fun a ↦ ⨆ n : ℕ, ((f a).restrict (closedDisc n) : Measure ℂ) A := by
    funext a
    have h3 : A = ⋃ n, A ∩ closedDisc n := by
      rw [← inter_iUnion, eq_comm, inter_eq_left]
      intro z _
      obtain ⟨n, hn⟩ := exists_subset_closedDisc (Bornology.isBounded_singleton (x := z))
      exact mem_iUnion.2 ⟨n, hn rfl⟩
    conv_lhs => rw [h3]
    rw [Monotone.measure_iUnion fun m n hmn ↦ inter_subset_inter_right A (closedDisc_mono hmn)]
    refine iSup_congr fun n ↦ ?_
    rw [PointMeasure.toMeasure_restrict, Measure.restrict_apply hA]
  rw [h2]
  exact Measurable.iSup fun n ↦
    (Measure.measurable_coe hA).comp (PointMeasure.measurable_toMeasure.comp (h n))

/-- The law of a locally finite configuration is determined by the laws of its restrictions to the
discs. -/
theorem ext_of_map_restrict_closedDisc [IsFiniteMeasure Q]
    (h : ∀ n, Q.map (fun ξ ↦ ξ.restrict (closedDisc n)) =
      Q'.map fun ξ ↦ ξ.restrict (closedDisc n)) :
    Q = Q' := by
  have hr (n : ℕ) := PointMeasure.measurable_restrict (measurableSet_closedDisc n)
  set C : Set (Set (PointMeasure ℂ)) :=
    {S | ∃ (n : ℕ) (A : Set (PointMeasure ℂ)), MeasurableSet A ∧
      S = (fun ξ : PointMeasure ℂ ↦ ξ.restrict (closedDisc n)) ⁻¹' A} with hC
  have hgen : (inferInstance : MeasurableSpace (PointMeasure ℂ)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have h1 : Measurable[MeasurableSpace.generateFrom C] fun ξ : PointMeasure ℂ ↦ ξ :=
        @measurable_of_restrict_closedDisc _ (MeasurableSpace.generateFrom C) _ fun n A hA ↦
          MeasurableSpace.measurableSet_generateFrom ⟨n, A, hA, rfl⟩
      exact fun S hS ↦ h1 hS
    · rintro _ ⟨n, A, hA, rfl⟩
      exact hr n hA
  have hpi : IsPiSystem C := by
    rintro _ ⟨n, A, hA, rfl⟩ _ ⟨m, B, hB, rfl⟩ _
    have key {i : ℕ} (hi : i ≤ max n m) (A : Set (PointMeasure ℂ)) :
        (fun ξ : PointMeasure ℂ ↦ ξ.restrict (closedDisc i)) ⁻¹' A =
          (fun ξ : PointMeasure ℂ ↦ ξ.restrict (closedDisc (max n m))) ⁻¹'
            ((fun ξ : PointMeasure ℂ ↦ ξ.restrict (closedDisc i)) ⁻¹' A) := by
      ext ξ
      simp only [mem_preimage]
      rw [PointMeasure.restrict_restrict _ (measurableSet_closedDisc i),
        inter_eq_left.2 (closedDisc_mono hi)]
    refine ⟨max n m, _, (hr n hA).inter (hr m hB), ?_⟩
    rw [preimage_inter, ← key (le_max_left n m) A, ← key (le_max_right n m) B]
  have hval (n : ℕ) (A : Set (PointMeasure ℂ)) (hA : MeasurableSet A) :
      Q ((fun ξ : PointMeasure ℂ ↦ ξ.restrict (closedDisc n)) ⁻¹' A) =
        Q' ((fun ξ : PointMeasure ℂ ↦ ξ.restrict (closedDisc n)) ⁻¹' A) := by
    rw [← Measure.map_apply (hr n) hA, h n, Measure.map_apply (hr n) hA]
  refine ext_of_generate_finite C hgen hpi ?_ ?_
  · rintro _ ⟨n, A, hA, rfl⟩
    exact hval n A hA
  · simpa only [preimage_univ] using hval 0 univ .univ

/-- **Source 1676-1677, exhaustion by discs.** Probabilities `Q n` on configurations, consistent
under restriction to the discs of radius `n`, are the laws in these discs of one locally finite
point process, whose law is unique. That `Q n` is concentrated on configurations in the disc of
radius `n` follows from the consistency. -/
theorem existsUnique_law_of_consistent {Q : ℕ → Measure (PointMeasure ℂ)}
    (hQ : ∀ n, IsProbabilityMeasure (Q n))
    (hcons : ∀ n, (Q (n + 1)).map (fun ξ ↦ ξ.restrict (closedDisc n)) = Q n) :
    ∃! P' : Measure (PointMeasure ℂ), IsProbabilityMeasure P' ∧
      ∀ n, P'.map (fun ξ ↦ ξ.restrict (closedDisc n)) = Q n := by
  have hself (n : ℕ) : (Q n).map (fun ξ ↦ ξ.restrict (closedDisc n)) = Q n := by
    conv_lhs => rw [← hcons n]
    rw [map_restrict_map_restrict _ (measurableSet_closedDisc n) (measurableSet_closedDisc n)
      subset_rfl,
      hcons n]
  obtain ⟨P', h1, h2⟩ := exists_glued_law measurableSet_closedDisc
    (fun _ ↦ Metric.isBounded_closedBall) closedDisc_mono
    (fun K hK ↦ exists_subset_closedDisc hK.isBounded) hQ hself hcons
  refine ⟨P', ⟨h1, h2⟩, fun P'' ⟨h3, h4⟩ ↦ ?_⟩
  exact ext_of_map_restrict_closedDisc fun n ↦ (h4 n).trans (h2 n).symm

/-- **Source 1676-1677.** The window laws define one locally finite point process: there is exactly
one law on the locally finite configurations in `ℂ` whose restriction to every bounded Borel set
`E` is the window law on `E`. -/
theorem DensityLimit.existsUnique_process (h : DensityLimit P ρ r) :
    ∃! P' : Measure (PointMeasure ℂ), IsProbabilityMeasure P' ∧
      ∀ E : Set ℂ, MeasurableSet E → Bornology.IsBounded E →
        IsWindowLaw r E (P'.map fun ξ ↦ ξ.restrict E) := by
  have hb (n : ℕ) : Bornology.IsBounded (closedDisc n) := Metric.isBounded_closedBall
  choose Q hQ using fun n ↦ h.exists_isWindowLaw (measurableSet_closedDisc n) (hb n)
  obtain ⟨P', ⟨h1, h2⟩, h3⟩ := existsUnique_law_of_consistent
    (fun n ↦ (hQ n).isProbabilityMeasure) fun n ↦
      h.map_restrict_windowLaw (measurableSet_closedDisc n)
      (measurableSet_closedDisc (n + 1)) (hb _) (closedDisc_mono n.le_succ) (hQ n) (hQ (n + 1))
  refine ⟨P', ⟨h1, fun E hE hEb ↦ ?_⟩, fun P'' ⟨h4, h5⟩ ↦ h3 P'' ⟨h4, fun n ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_subset_closedDisc hEb
    obtain ⟨QE, hQE⟩ := h.exists_isWindowLaw hE hEb
    rwa [← map_restrict_map_restrict P' hE (measurableSet_closedDisc n) hn, h2 n,
      h.map_restrict_windowLaw hE (measurableSet_closedDisc n) (hb n) hn hQE (hQ n)]
  · exact (h5 _ (measurableSet_closedDisc n) (hb n)).unique (hQ n)

/-- The approximating processes converge to the process defined by the window laws, in total
variation on every bounded Borel set. -/
theorem DensityLimit.convergesLocallyInTV_of_isWindowLaw (h : DensityLimit P ρ r)
    {P' : Measure (PointMeasure ℂ)} (hP' : ∀ E : Set ℂ, MeasurableSet E → Bornology.IsBounded E →
      IsWindowLaw r E (P'.map fun ξ ↦ ξ.restrict E)) : ConvergesLocallyInTV P P' :=
  fun E hE hEb ↦ h.tendsto_isWindowLaw hE hEb (hP' E hE hEb)

end AKMW.Processes

end
