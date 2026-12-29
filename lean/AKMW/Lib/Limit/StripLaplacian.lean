module

public import AKMW.Lib.Limit.HalfLine
public import AKMW.Defs.PsiLim
public import AKMW.Defs.Strip
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# The weak Laplacian of `Ψ = |z|² - 2 d_I(Re z)²` (1043-1045)

`∫ Ψ Δφ = 4 ∫_{S_I} φ` for `φ` smooth with compact support.
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace

public section

namespace AKMW.Limit

variable {S : Set ℝ} {φ : ℂ → ℝ}

theorem integral_complex (F : ℂ → ℝ) : ∫ z, F z = ∫ p : ℝ × ℝ, F ⟨p.1, p.2⟩ := by
  rw [← volume_preserving_equiv_real_prod.symm.integral_comp
    measurableEquivRealProd.symm.measurableEmbedding]
  rfl

/-- `∫ u(Re z) Δφ = 2 ∫_{Re z ∉ S} φ`, `u = d_S²`, for every nonempty closed interval `S`. -/
theorem integral_dI_sq_laplacian (hcl : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty)
    (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ∫ z : ℂ, dI S z.re ^ 2 * (Laplacian.laplacian φ : ℂ → ℝ) z = 2 * ∫ z in (strip S)ᶜ, φ z := by
  have hd := continuous_dI S
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hgen : ∀ v : ℂ, ContDiff ℝ 1 fun w ↦ fderiv ℝ φ w v := fun v ↦
    hφ1.clm_apply contDiff_const
  have hgens : ∀ v : ℂ, HasCompactSupport fun w ↦ fderiv ℝ φ w v := fun v ↦ hs.fderiv_apply ℝ v
  let A : ℂ → ℂ → ℝ := fun v z ↦ fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z v
  have hA : ∀ v, Continuous (A v) := fun v ↦
    ((hgen v).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hAs : ∀ v, HasCompactSupport (A v) := fun v ↦ (hgens v).fderiv_apply ℝ v
  have hlap : ∀ z, (Laplacian.laplacian φ : ℂ → ℝ) z = A 1 z + A I z := fun z ↦
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hφ1.differentiable (by norm_num)) z)
  -- derivatives along the coordinate lines
  have hx : ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ (⟨t, y⟩ : ℂ)) 1 x := fun x y ↦ by
    have := (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [Complex.ext_iff]
  have hy : ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ (⟨x, t⟩ : ℂ)) I y := fun x y ↦ by
    have := ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [Complex.ext_iff]
  have cx : ∀ y : ℝ, Continuous fun t : ℝ ↦ (⟨t, y⟩ : ℂ) := fun y ↦
    continuous_iff_continuousAt.2 fun x ↦ (hx x y).continuousAt
  have cy : ∀ x : ℝ, Continuous fun t : ℝ ↦ (⟨x, t⟩ : ℂ) := fun x ↦
    continuous_iff_continuousAt.2 fun y ↦ (hy x y).continuousAt
  have csx : ∀ {F : ℂ → ℝ}, HasCompactSupport F → ∀ y : ℝ,
      HasCompactSupport fun t : ℝ ↦ F ⟨t, y⟩ := fun hF y ↦
    hF.comp_isClosedEmbedding
      (Function.LeftInverse.isClosedEmbedding (f := Complex.re) (fun t ↦ rfl) continuous_re (cx y))
  have csy : ∀ {F : ℂ → ℝ}, HasCompactSupport F → ∀ x : ℝ,
      HasCompactSupport fun t : ℝ ↦ F ⟨x, t⟩ := fun hF x ↦
    hF.comp_isClosedEmbedding
      (Function.LeftInverse.isClosedEmbedding (f := Complex.im) (fun t ↦ rfl) continuous_im (cy x))
  have ipair : ∀ {F : ℂ → ℝ}, Integrable F → Integrable fun p : ℝ × ℝ ↦ F ⟨p.1, p.2⟩ := fun hF ↦
    (volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      measurableEquivRealProd.symm.measurableEmbedding).2 hF
  have iu : ∀ v, Integrable fun z : ℂ ↦ dI S z.re ^ 2 * A v z := fun v ↦
    (((hd.comp continuous_re).pow 2).mul (hA v)).integrable_of_hasCompactSupport (hAs v).mul_left
  have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hs
  have hSm : MeasurableSet (strip S) := measurable_re hcl.measurableSet
  have e1 : ∫ z : ℂ, dI S z.re ^ 2 * A 1 z = 2 * ∫ z in (strip S)ᶜ, φ z := by
    rw [integral_complex, Measure.volume_eq_prod, integral_prod_symm _ (ipair (iu 1)),
      ← integral_indicator hSm.compl, integral_complex, Measure.volume_eq_prod,
      integral_prod_symm _ (ipair (iφ.indicator hSm.compl)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have h1 : ∀ x, HasDerivAt (fun t : ℝ ↦ φ ⟨t, y⟩) (fderiv ℝ φ ⟨x, y⟩ 1) x := fun x ↦
      ((hφ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt x (hx x y)
    have h2 : ∀ x, HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ ⟨t, y⟩ 1) (A 1 ⟨x, y⟩) x := fun x ↦
      (((hgen 1).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt x (hx x y)
    have h3 := integral_dI_sq_mul hcl ho hne h1 h2 ((hA 1).comp (cx y)) (csx hs y)
    simp only
    rw [h3, ← integral_indicator hcl.measurableSet.compl]
    rfl
  have e2 : ∫ z : ℂ, dI S z.re ^ 2 * A I z = 0 := by
    rw [integral_complex, Measure.volume_eq_prod, integral_prod _ (ipair (iu I))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.zero_apply]
    rw [integral_const_mul, integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun t : ℝ ↦ fderiv ℝ φ ⟨x, t⟩ I) (fun y ↦
        (((hgen I).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt y (hy x y))
      (((hA I).comp (cy x)).integrable_of_hasCompactSupport (csy (hAs I) x))
      (((hgen I).continuous.comp (cy x)).integrable_of_hasCompactSupport (csy (hgens I) x)),
      mul_zero]
  simp_rw [hlap, mul_add]
  rw [integral_add (iu 1) (iu I), e1, e2, add_zero]

theorem laplacian_eq_zero_of_notMem {z : ℂ} (hz : z ∉ tsupport φ) :
    (Laplacian.laplacian φ : ℂ → ℝ) z = 0 := by
  have h0 : φ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hz
  rw [(laplacian_congr_nhds h0).eq_of_nhds]; simp

theorem hasCompactSupport_laplacian (hs : HasCompactSupport φ) :
    HasCompactSupport (Laplacian.laplacian φ : ℂ → ℝ) :=
  hs.mono' fun z hz ↦ by
    by_contra hcon
    exact hz (laplacian_eq_zero_of_notMem hcon)

/-- `∫ u Δφ = 0` for `u` harmonic on the plane and `φ` smooth with compact support. -/
theorem integral_harmonic_laplacian {u : ℂ → ℝ} (hu : HarmonicOnNhd u univ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) :
    ∫ z, u z * (Laplacian.laplacian φ : ℂ → ℝ) z = 0 := by
  have h := (HarmonicOnNhd.weaklyHarmonicOn (μ := volume) (Ω := ⊤) (by simpa using hu))
  have h' := h.integral_laplacian_smul_eq_zero ⟨φ, hφ, hs, by simp⟩
  rw [← h']
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])

theorem harmonicOnNhd_re {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    HarmonicOnNhd (fun z ↦ (f z).re) univ := fun z _ ↦
  AnalyticAt.harmonicAt_re (Differentiable.analyticAt hf z)

theorem strip_singleton : strip ({0} : Set ℝ) = {z | z.re = 0} := rfl

theorem volume_strip_zero : volume (strip ({0} : Set ℝ)) = 0 := by
  have : strip ({0} : Set ℝ) = measurableEquivRealProd ⁻¹' ({0} ×ˢ univ) := by
    ext z; simp [strip, measurableEquivRealProd_apply]
  rw [this, volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

theorem integral_lin {A B C : ℂ → ℝ} (hA : Integrable A) (hB : Integrable B) (hC : Integrable C) :
    ∫ z, (2 * A z - B z - 2 * C z) = 2 * (∫ z, A z) - (∫ z, B z) - 2 * (∫ z, C z) := by
  have h1 : ∫ z, (2 * A z - B z - 2 * C z) = (∫ z, (2 * A z - B z)) - (∫ z, 2 * C z) :=
    integral_sub ((hA.const_mul 2).sub hB) (hC.const_mul 2)
  have h2 : ∫ z, (2 * A z - B z) = (∫ z, 2 * A z) - (∫ z, B z) :=
    integral_sub (hA.const_mul 2) hB
  rw [h1, h2, integral_const_mul, integral_const_mul]

/-- The weak Laplacian of the limit (1043-1045). -/
theorem integral_PsiLim_laplacian (hS : IsStripInterval S)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) :
    ∫ z, PsiLim S z * (Laplacian.laplacian φ : ℂ → ℝ) z = 4 * ∫ z in strip S, φ z := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le two_le_smooth
  have hne : S.Nonempty := hS.interior.mono interior_subset
  have hΔ : Continuous (Laplacian.laplacian φ : ℂ → ℝ) := hφ2.continuous_laplacian
  have hΔs : HasCompactSupport (Laplacian.laplacian φ : ℂ → ℝ) := hasCompactSupport_laplacian hs
  have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hs
  have hSm : MeasurableSet (strip S) := measurable_re hS.closed.measurableSet
  have i : ∀ {u : ℂ → ℝ}, Continuous u → Integrable fun z ↦ u z * (Laplacian.laplacian φ : ℂ → ℝ) z :=
    fun hu ↦ (hu.mul hΔ).integrable_of_hasCompactSupport hΔs.mul_left
  have e1 := integral_dI_sq_laplacian hS.closed hS.ordConnected hne hφ2 hs
  have e2 := integral_dI_sq_laplacian (S := {0}) isClosed_singleton ordConnected_singleton
    (singleton_nonempty 0) hφ2 hs
  have e3 := integral_harmonic_laplacian (u := fun z ↦ (z ^ 2).re)
    (harmonicOnNhd_re (differentiable_id.pow 2)) hφ hs
  have e4 : ∫ z in (strip ({0} : Set ℝ))ᶜ, φ z = ∫ z, φ z := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact compl_mem_ae_iff.2 volume_strip_zero
  have c1 : Continuous fun z : ℂ ↦ dI S z.re ^ 2 := ((continuous_dI S).comp continuous_re).pow 2
  have c2 : Continuous fun z : ℂ ↦ dI ({0} : Set ℝ) z.re ^ 2 :=
    ((continuous_dI {0}).comp continuous_re).pow 2
  have c3 : Continuous fun z : ℂ ↦ (z ^ 2).re := by fun_prop
  have hpt : ∀ z, PsiLim S z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      2 * (dI ({0} : Set ℝ) z.re ^ 2 * (Laplacian.laplacian φ : ℂ → ℝ) z) -
        (z ^ 2).re * (Laplacian.laplacian φ : ℂ → ℝ) z -
        2 * (dI S z.re ^ 2 * (Laplacian.laplacian φ : ℂ → ℝ) z) := fun z ↦ by
    have h0 : dI ({0} : Set ℝ) z.re ^ 2 = z.re ^ 2 := by simp [dI]
    rw [PsiLim, h0, Complex.sq_norm, normSq_apply]
    simp [pow_two]; ring
  simp_rw [hpt]
  rw [integral_lin (i c2) (i c3) (i c1), e1, e2, e3, e4, ← integral_add_compl hSm iφ]
  ring

end AKMW.Limit

end
