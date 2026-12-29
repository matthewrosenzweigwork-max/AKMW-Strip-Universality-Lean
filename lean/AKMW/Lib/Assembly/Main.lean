module

public import AKMW.Lib.Assembly.Kernels
public import AKMW.Lib.Dbar.Approx
public import AKMW.Lib.Processes.KkerLimit
public import AKMW.Lib.Processes.HardWeight

/-!
# Local limits from convergence in area (paper 501-530, 1606-1688)

The main theorem along particle numbers `n j → ∞`, and the locally uniform convergence off the walls
for hard confinement.
-/

open MeasureTheory Filter Topology Set Metric Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {n : ℕ → ℕ} {lam : ℕ → ℝ≥0∞}
  {lamInf : ℝ≥0∞} {a : ℕ → ℂ} {S : Set ℝ}

/-- Kernel convergence (1548-1604) along `n j → ∞`, with existence of the orthonormal bases. -/
theorem kernel_convergence_along (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop)
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hpos : ∀ j, lam j ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    (∀ j, 1 ≤ n j → ∃ P, IsOrthonormalPoly (weight Q σ D (n j) (lam j)) (n j) P) ∧
    ∀ P : ∀ j, Fin (n j) → ℂ[X],
      (∀ j, 1 ≤ n j → IsOrthonormalPoly (weight Q σ D (n j) (lam j)) (n j) (P j)) →
      TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦
          LN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) x.1 x.2)
        (fun x ↦ Lker S lamInf x.1 x.2) atTop :=
  ⟨fun j hj ↦ exists_isOrthonormalPoly_weight (hset.imp id And.left) (hset.imp id fun h ↦ h.2 j)
    (hpos j) hj, fun _ hP ↦
    KernelSeq.tendsto_LN ⟨hset, hp, hc, hn, ha, hS, harea, hpos, hlam, hP⟩
      fun _ _ hχ ↦ Dbar.weighted_approximation_along hset hp hc hn ha θ hS harea hχ⟩

/-- The inputs of the process step (1606-1688): orthonormal polynomials for which the kernels
converge, together with the convergence and the bounds of the weights `M_{n j}`. -/
theorem exists_kernels (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop)
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hpos : ∀ j, lam j ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    ∃ P : ∀ j, Fin (n j) → ℂ[X],
      (∀ᶠ j in atTop, Measurable (weight Q σ D (n j) (lam j))) ∧
      (∀ᶠ j in atTop, ∀ z, weight Q σ D (n j) (lam j) z ≠ ∞) ∧
      (∀ᶠ j in atTop, 0 < scale (fieldLap Q p) (n j)) ∧
      (∀ᶠ j in atTop, IsOrthonormalPoly (weight Q σ D (n j) (lam j)) (n j) (P j)) ∧
      TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦
          LN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) (P j) x.1 x.2)
        (fun x ↦ Lker S lamInf x.1 x.2) atTop ∧
      (∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
        ‖(MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
          z).toReal - mLim S lamInf z‖ₑ ∂area) atTop (𝓝 0)) ∧
      (∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
        MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z ≤
          ENNReal.ofReal B) ∧
      (lamInf ≠ ⊤ → TendstoLocallyUniformly (fun j z ↦
        (MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
          z).toReal) (mLim S lamInf) atTop) := by
  obtain ⟨hex, hker⟩ := kernel_convergence_along hset hp hc hn ha θ hS harea hpos hlam
  have hex' (j : ℕ) : ∃ P : Fin (n j) → ℂ[X],
      1 ≤ n j → IsOrthonormalPoly (weight Q σ D (n j) (lam j)) (n j) P := by
    by_cases hj : 1 ≤ n j
    · obtain ⟨P, hP⟩ := hex j hj
      exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hj⟩
  choose P hP using hex'
  have hn1 : ∀ᶠ j in atTop, 1 ≤ n j := hn.eventually_ge_atTop 1
  obtain ⟨-, h1, -, h2, h3⟩ := limit_potential_along hset hp hc hn ha θ hS harea hlam
  have hset' : FreeSetting Q σ D ∨ LocalDroplet Q σ D := hset.imp id And.left
  have hloc (j : ℕ) : FreeSetting Q σ D ∨ lam j = ⊤ := hset.imp id fun h ↦ h.2 j
  refine ⟨P, ?_, ?_, ?_, ?_, hker P hP, h1, h3, h2⟩
  · filter_upwards [hn1] with j hj using measurable_weight hset' (hloc j) hj (hpos j)
  · filter_upwards [hn1] with j hj using weight_ne_top hset' (hloc j) hj (hpos j)
  · filter_upwards [hn1] with j hj using Limit.scale_pos hc hj
  · filter_upwards [hn1] with j hj using hP j hj

/-- T2, `th:main` (501-522, 524), along particle numbers `n j → ∞`. -/
theorem local_area_universality_along (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop)
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hpos : ∀ j, lam j ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    LocalLimit n (fun j ↦ weight Q σ D (n j) (lam j)) a (fun j ↦ scale (fieldLap Q p) (n j)) θ
      (Kker S lamInf) {_z | lamInf ≠ ⊤} := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_kernels hset hp hc hn ha θ hS harea hpos hlam
  exact localLimit_Kker hS h1 h2 h3 h4 h5 h6 h7 h8

/-- The rescaled droplets are measurable. -/
theorem measurableSet_rescaledSet (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (b : ℂ)
    (s t : ℝ) : MeasurableSet (rescaledSet D b s t) :=
  (continuous_chart _ _ _).measurable (measurableSet_of_setting hset)

/-- Source 1636-1641: for `λ_N = ∞`, locally uniform convergence of the indicators off the walls
gives locally uniform convergence of the weights `M_{n j}` off the walls. -/
theorem tendsto_MN_hard (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop)
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (hind : TendstoLocallyUniformlyOn
      (fun j ↦ (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)).indicator
        fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) :
    TendstoLocallyUniformlyOn (fun j z ↦
      (MN Q (weight Q σ D (n j) ⊤) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z).toReal)
      (mLim S ⊤) atTop (frontier (strip S))ᶜ := by
  obtain ⟨U, H⟩ := exists_seqData hset (densityNear_of_setting hset hp hc) hc hn ha θ hS
    (convergesInArea_of_indicator (fun j ↦ measurableSet_rescaledSet hset _ _ _) hS hind)
  exact tendstoLocallyUniformlyOn_MN_top H hind

/-- N18 (524-530, 1636-1641) along particle numbers `n j → ∞`: for hard confinement, if the
indicators of the rescaled droplets converge locally uniformly off the walls, the local limit holds
with locally uniform convergence of the `k`-point functions off the walls. -/
theorem hard_local_limit_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop)
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (hind : TendstoLocallyUniformlyOn
      (fun j ↦ (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)).indicator
        fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) :
    LocalLimit n (fun j ↦ weight Q σ D (n j) ⊤) a (fun j ↦ scale (fieldLap Q p) (n j)) θ
      (Kker S ⊤) (frontier (strip S))ᶜ := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_kernels (lam := fun _ ↦ ⊤) (lamInf := ⊤)
    (hset.imp id fun h ↦ ⟨h, fun _ ↦ rfl⟩) hp hc hn ha θ hS
    (convergesInArea_of_indicator (fun j ↦ measurableSet_rescaledSet hset _ _ _) hS hind)
    (fun _ ↦ ENNReal.top_ne_zero) tendsto_const_nhds
  rw [Kker_eq_weightedKernel]
  exact localLimit_of_kernels h1 h2 h3 h4 h5
    (Fourier.measurable_mLim hS.measurableSet ⊤) (Fourier.mLim_nonneg S ⊤) h6 h7
    (tendsto_MN_hard hset hp hc hn ha θ hS hind) (continuousOn_mLim_top S)

/-- N18 (524-530, 1636-1641) for all `N`. -/
theorem hard_locally_uniform (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ)
    (hS : IsStripInterval S)
    (hind : TendstoLocallyUniformlyOn
      (fun N ↦ (rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)).indicator fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) (k : ℕ) (hk : 1 ≤ k) :
    TendstoLocallyUniformlyOn (fun N ↦ kPoint (weight Q σ D N ⊤) N (a N)
      (scale (fieldLap Q p) N) (θ N) k) (detK (Kker S ⊤) k) atTop
      {z | ∀ i, z i ∉ frontier (strip S)} := by
  obtain ⟨P, -, -, -, h⟩ := hard_local_limit_along (n := id) hset hp hc tendsto_id ha θ hS hind
  exact (h k hk).2

/-- S4 (1684-1688): convergence of the Laplace functionals. -/
theorem laplace_functional_tendsto
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf))
    {P : Measure (TauCeti.PointMeasure ℂ)}
    (hP : TauCeti.IsDeterminantal P id (Kker S lamInf) area)
    {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) (hh0 : ∀ z, 0 ≤ h z) :
    Tendsto (fun N ↦ ∫ ξ : TauCeti.PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ))
        ∂processLaw (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N))
      atTop (𝓝 (∫ ξ : TauCeti.PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ)) ∂P)) :=
  tendsto_laplace_of_localLimit (n := id) hS
    (local_area_universality_along (n := id) hset hp hc tendsto_id ha θ hS harea hpos hlam)
    hP hh hhc hh0

/-- The local limit on a smaller set of locally uniform convergence. -/
theorem localLimit_mono {w : ℕ → ℂ → ℝ≥0∞} {s θ : ℕ → ℝ} {K : ℂ → ℂ → ℂ} {U V : Set ℂ}
    (h : LocalLimit n w a s θ K U) (hV : V ⊆ U) : LocalLimit n w a s θ K V := by
  obtain ⟨P, h1, h2, h3, h4⟩ := h
  exact ⟨P, h1, h2, h3, fun k hk ↦ ⟨(h4 k hk).1, (h4 k hk).2.mono fun z hz i ↦ hV (hz i)⟩⟩

end AKMW.Assembly

end
