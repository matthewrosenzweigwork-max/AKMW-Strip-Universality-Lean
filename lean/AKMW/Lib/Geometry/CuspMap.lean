module

public import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
public import TauCeti.Analysis.Complex.LocalNormalForm
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import AKMW.Defs.IsConformalCusp
public import AKMW.Lib.Geometry.Double

/-!
# The boundary parametrization at a conformal cusp (653-656)

By the Riemann mapping theorem and Carathéodory's theorem there is a conformal map of the upper half
plane onto the Jordan domain `B_r(p) \ D` which extends to a homeomorphism of the closures with
`0 ↦ p`. The definition of a cusp continues it analytically to a map `Ψ` with `Ψ'(0) = 0`.
Injectivity forces the order of vanishing to be exactly two.
-/

open Filter Topology Set Metric Complex Bornology

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p : ℂ}

theorem im_neg_inv (z : ℂ) : (-z⁻¹).im = z.im / normSq z := by rw [neg_im, inv_im]; ring

theorem im_neg_inv_pos {z : ℂ} (h : 0 < z.im) : 0 < (-z⁻¹).im := by
  rw [im_neg_inv]
  exact div_pos h (normSq_pos.2 fun h0 ↦ by simp [h0] at h)

theorem im_neg_inv_nonneg {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (-z⁻¹).im := by
  rw [im_neg_inv]; exact div_nonneg h (normSq_nonneg z)

/-- (653-656) The analytic parametrization at a cusp: it is injective on a closed half disc, has a
critical point at `0`, and near `p` its values on small open half discs are exactly the complement
of `D`. -/
theorem cusp_map (hD : IsClosed D) (h : IsConformalCusp D p) :
    ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = p ∧ deriv Ψ 0 = 0 ∧ ∃ ρ₀ > 0,
      InjOn Ψ ({z | 0 ≤ z.im} ∩ ball 0 ρ₀) ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∃ ε > 0, ∀ Z ∈ ball p ε,
        (Z ∉ D ↔ ∃ z : ℂ, 0 < z.im ∧ ‖z‖ < ρ ∧ Ψ z = Z) := by
  obtain ⟨hp, r, hr, hJ, hΦ⟩ := h
  set U := ball p r \ D with hU
  have hpD : p ∈ D := hD.frontier_subset hp
  have hpU : p ∈ frontier U := by
    refine ⟨?_, fun h ↦ (interior_subset h).2 hpD⟩
    have h1 : p ∈ closure Dᶜ := by rw [frontier_eq_closure_inter_closure] at hp; exact hp.2
    have h2 : p ∈ ball p r ∩ closure Dᶜ := ⟨mem_ball_self hr, h1⟩
    exact isOpen_ball.inter_closure h2
  obtain ⟨f, f1, f2, f3, f4, -, f6⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier hJ.isOpen
      hJ.connected hJ.bounded hJ.jordan hpU
  set Φ : ℂ → ℂ := fun z ↦ f (-z⁻¹) with hΦdef
  have hne : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h0 ↦ by simp [h0] at hz
  have c1 : DifferentiableOn ℂ Φ {z | 0 < z.im} := by
    refine f2.comp (fun z hz ↦ ?_) fun z hz ↦ im_neg_inv_pos hz
    exact ((differentiableAt_inv (hne z hz)).neg).differentiableWithinAt
  have c2 : InjOn Φ {z | 0 < z.im} := fun z hz w hw hzw ↦ by
    have := f3.injOn (im_neg_inv_pos hz) (im_neg_inv_pos hw) hzw
    exact inv_injective (neg_injective this)
  have c3 : Φ '' {z | 0 < z.im} = U := by
    rw [← f3.image_eq]
    ext Z
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, im_neg_inv_pos hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨-w⁻¹, im_neg_inv_pos hw, ?_⟩
      simp only [hΦdef]; rw [inv_neg, neg_neg, inv_inv]
  have hTinv : Tendsto (fun z : ℂ ↦ -z⁻¹) (𝓝[{z | 0 < z.im}] 0)
      (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · have h1 : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[≠] 0) (cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
      refine (tendsto_neg_cobounded.comp h1).mono_left (nhdsWithin_mono 0 fun z hz ↦ hne z hz)
    · filter_upwards [self_mem_nhdsWithin] with z hz using (im_neg_inv_pos hz).le
  have c4 : Tendsto Φ (𝓝[{z | 0 < z.im}] 0) (𝓝 p) := f6.comp hTinv
  obtain ⟨Ψ, hΨ, hΨΦ, hΨd⟩ := hΦ Φ c1 c2 c3 c4
  obtain ⟨ρ₀, hρ₀, h1⟩ := Metric.eventually_nhds_iff.1 (hΨ.eventually_analyticAt.and hΨΦ)
  -- approach from above
  have happ : ∀ z : ℂ, Tendsto (fun t : ℝ ↦ z + t * I) (𝓝[>] 0) (𝓝 z) := by
    intro z
    have : ContinuousAt (fun t : ℝ ↦ z + t * I) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [ofReal_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have happ2 : ∀ z : ℂ, 0 ≤ z.im →
      Tendsto (fun t : ℝ ↦ z + t * I) (𝓝[>] 0) (𝓝[{z | 0 < z.im}] z) := by
    intro z hz
    refine tendsto_nhdsWithin_iff.2 ⟨happ z, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    change 0 < (z + t * I).im
    simpa using by linarith
  have hball : ball (0 : ℂ) ρ₀ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hρ₀
  have hΨ0 : Ψ 0 = p := by
    have l1 : Tendsto (fun t : ℝ ↦ Ψ (0 + t * I)) (𝓝[>] 0) (𝓝 (Ψ 0)) :=
      hΨ.continuousAt.tendsto.comp (happ 0)
    have l2 : Tendsto (fun t : ℝ ↦ Φ (0 + t * I)) (𝓝[>] 0) (𝓝 p) := c4.comp (happ2 0 le_rfl)
    refine tendsto_nhds_unique (l1.congr' ?_) l2
    filter_upwards [(happ2 0 le_rfl).eventually self_mem_nhdsWithin,
      (happ 0).eventually hball] with t h2 h3
    exact (h1 (mem_ball.1 h3)).2 h2
  have hclosed : ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → ‖z‖ < ρ₀ → Ψ z = f (-z⁻¹) := by
    intro z hz hz0 hzρ
    have hzb : z ∈ ball (0 : ℂ) ρ₀ := by simpa using hzρ
    have l1 : Tendsto (fun t : ℝ ↦ Ψ (z + t * I)) (𝓝[>] 0) (𝓝 (Ψ z)) :=
      (h1 (mem_ball.1 hzb)).1.continuousAt.tendsto.comp (happ z)
    have l2 : Tendsto (fun t : ℝ ↦ f (-(z + t * I)⁻¹)) (𝓝[>] 0) (𝓝 (f (-z⁻¹))) := by
      refine (f1 (-z⁻¹) (im_neg_inv_nonneg hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuousAt_inv₀ hz0).neg).tendsto.comp (happ z)
      · filter_upwards [(happ2 z hz).eventually self_mem_nhdsWithin] with t ht
        exact (im_neg_inv_pos ht).le
    refine tendsto_nhds_unique (l1.congr' ?_) l2
    filter_upwards [(happ2 z hz).eventually self_mem_nhdsWithin,
      (happ z).eventually (isOpen_ball.mem_nhds hzb)] with t h2 h3
    exact (h1 (mem_ball.1 h3)).2 h2
  refine ⟨Ψ, hΨ, hΨ0, hΨd, ρ₀, hρ₀, ?_, ?_⟩
  · rintro z ⟨hz, hzρ⟩ w ⟨hw, hwρ⟩ hzw
    have hzρ : ‖z‖ < ρ₀ := by simpa using hzρ
    have hwρ : ‖w‖ < ρ₀ := by simpa using hwρ
    have hnep : ∀ u : ℂ, 0 ≤ u.im → u ≠ 0 → ‖u‖ < ρ₀ → Ψ u ≠ p := fun u h2 h3 h4 ↦ by
      rw [hclosed u h2 h3 h4]
      exact (f4.mapsTo (im_neg_inv_nonneg h2)).2
    by_cases hz0 : z = 0
    · by_contra hne
      have hw0 : w ≠ 0 := fun h ↦ hne (by rw [hz0, h])
      exact hnep w hw hw0 hwρ (by rw [← hzw, hz0, hΨ0])
    · by_cases hw0 : w = 0
      · exact absurd (by rw [hzw, hw0, hΨ0]) (hnep z hz hz0 hzρ)
      · rw [hclosed z hz hz0 hzρ, hclosed w hw hw0 hwρ] at hzw
        exact inv_injective (neg_injective
          (f4.injOn (im_neg_inv_nonneg hz) (im_neg_inv_nonneg hw) hzw))
  · intro ρ hρ
    have hK : IsCompact (f '' ({z | 0 ≤ z.im} ∩ closedBall 0 ρ⁻¹)) :=
      ((isCompact_closedBall 0 ρ⁻¹).inter_left (isClosed_le continuous_const continuous_im)
        ).image_of_continuousOn (f1.mono inter_subset_left)
    have hpK : p ∉ f '' ({z | 0 ≤ z.im} ∩ closedBall 0 ρ⁻¹) := by
      rintro ⟨z, hz, hzp⟩
      exact (f4.mapsTo hz.1).2 hzp
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hpK)
    refine ⟨min ε r, by positivity, fun Z hZ ↦ ?_⟩
    have hZr : Z ∈ ball p r := ball_subset_ball (min_le_right _ _) hZ
    have hZU : Z ∉ D ↔ Z ∈ U := by simp [hU, hZr]
    rw [hZU]
    constructor
    · intro h2
      obtain ⟨w, hw, rfl⟩ := f3.surjOn h2
      have hw : 0 < w.im := hw
      have h3 : ρ⁻¹ < ‖w‖ := by
        by_contra hcon
        push Not at hcon
        exact hεK (ball_subset_ball (min_le_left _ _) hZ) ⟨w, ⟨hw.le, by simpa using hcon⟩, rfl⟩
      have h4 : ‖-w⁻¹‖ < ρ := by
        rw [norm_neg, norm_inv]
        exact inv_lt_of_inv_lt₀ hρ.1 h3
      refine ⟨-w⁻¹, im_neg_inv_pos hw, h4, ?_⟩
      rw [hclosed _ (im_neg_inv_pos hw).le (hne _ (im_neg_inv_pos hw)) (h4.trans_le hρ.2),
        inv_neg, neg_neg, inv_inv]
    · rintro ⟨z, hz, hzρ, rfl⟩
      rw [(h1 (by rw [dist_zero_right]; exact hzρ.trans_le hρ.2)).2 hz]
      exact c3 ▸ mem_image_of_mem Φ hz

/-- (654-656) A map which is injective on a half disc and has a critical point at `0` vanishes there
to order exactly two. -/
theorem order_eq_two {Ψ : ℂ → ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (hd : deriv Ψ 0 = 0) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hinj : InjOn Ψ ({z | 0 ≤ z.im} ∩ ball 0 ρ₀)) :
    analyticOrderAt (fun z ↦ Ψ z - Ψ 0) 0 = (2 : ℕ) := by
  have hg : AnalyticAt ℂ (fun z ↦ Ψ z - Ψ 0) 0 := hΨ.sub analyticAt_const
  have htop : analyticOrderAt (fun z ↦ Ψ z - Ψ 0) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
    have hm : 0 < min ε ρ₀ / 2 := by positivity
    have hlt : ‖((min ε ρ₀ / 2 : ℝ) : ℂ)‖ < min ε ρ₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hm.le]; linarith
    have h2 := h1 (y := ((min ε ρ₀ / 2 : ℝ) : ℂ)) (by
      rw [dist_zero_right]; exact hlt.trans_le (min_le_left _ _))
    have h3 := hinj ⟨by simp, by simpa using hlt.trans_le (min_le_right _ _)⟩
      ⟨by simp, mem_ball_self hρ₀⟩ (sub_eq_zero.1 h2)
    exact hm.ne' (by exact_mod_cast h3)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  have hn : analyticOrderAt (fun z ↦ Ψ z - Ψ 0) 0 = (n : ℕ) := hn.symm
  have h2n : 2 ≤ n := by
    have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ Ψ z - Ψ 0) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
      intro i hi
      interval_cases i
      · simp
      · rw [iteratedDeriv_one, deriv_sub_const, hd]
    rw [hn] at h2
    exact_mod_cast h2
  suffices hn2 : n ≤ 2 by rw [hn, le_antisymm hn2 h2n]
  by_contra h3
  push Not at h3
  obtain ⟨e, he0, he00, -, -, hes, hpow⟩ :=
    hΨ.exists_openPartialHomeomorph_sub_eq_pow (by omega) hn univ_mem
  have ht0 : (0 : ℂ) ∈ e.target := by rw [← he00]; exact e.map_source he0
  have hs0 : e.symm 0 = 0 := by
    have := e.left_inv he0; rwa [he00] at this
  have hb : deriv e.symm 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hes.differentiableOn
    e.open_target e.symm.injOn ht0
  set b := deriv e.symm 0 with hbdef
  have hder : HasDerivAt e.symm b 0 := (hes 0 ht0).differentiableAt.hasDerivAt
  have hn0 : (0 : ℝ) < n := by positivity
  set ω : ℂ := exp (2 * Real.pi * I / n) with hω
  have hωn : ω ^ n = 1 := (isPrimitiveRoot_exp n (by omega)).pow_eq_one
  have hω1 : ω ≠ 1 := (isPrimitiveRoot_exp n (by omega)).ne_one (by omega)
  set v : ℂ := exp ((Real.pi / 2 - Real.pi / n : ℝ) * I) / b with hv
  have hv0 : v ≠ 0 := div_ne_zero (exp_ne_zero _) hb
  have hπ := Real.pi_pos
  have hπn : Real.pi / n < Real.pi / 2 := by
    apply div_lt_div_of_pos_left hπ two_pos; exact_mod_cast h3
  have hπn0 : 0 < Real.pi / n := by positivity
  have i1 : 0 < (b * v).im := by
    rw [hv, mul_div_cancel₀ _ hb, exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have i2 : 0 < (b * (ω * v)).im := by
    have : b * (ω * v) = exp ((Real.pi / 2 + Real.pi / n : ℝ) * I) := by
      rw [hv, hω, show b * (exp (2 * Real.pi * I / n) *
        (exp ((Real.pi / 2 - Real.pi / n : ℝ) * I) / b)) = exp (2 * Real.pi * I / n) *
        exp ((Real.pi / 2 - Real.pi / n : ℝ) * I) by field_simp, ← exp_add]
      congr 1; push_cast; ring
    rw [this, exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hT : ∀ u : ℂ, Tendsto (fun t : ℝ ↦ (0 : ℂ) + t * u) (𝓝[>] 0) (𝓝 0) := by
    intro u
    have : ContinuousAt (fun t : ℝ ↦ (0 : ℂ) + t * u) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [ofReal_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ e.target ∧ e.symm ζ ∈ ball (0 : ℂ) ρ₀ := by
    refine Filter.Eventually.and (p := fun ζ ↦ ζ ∈ e.target) (e.open_target.mem_nhds ht0) ?_
    have := (hes 0 ht0).continuousAt.tendsto
    rw [hs0] at this
    exact this.eventually (ball_mem_nhds 0 hρ₀)
  obtain ⟨t, ⟨⟨p1, p2⟩, q1, q2⟩, ht⟩ := ((((eventually_im_pos hder (by rw [hs0]; rfl) i1).and
    (eventually_im_pos hder (by rw [hs0]; rfl) i2)).and
    (((hT v).eventually hnear).and ((hT (ω * v)).eventually hnear))).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  have e1 := hpow _ (e.map_target q1.1)
  have e2 := hpow _ (e.map_target q2.1)
  rw [e.right_inv q1.1] at e1
  rw [e.right_inv q2.1] at e2
  have e3 : ((0 : ℂ) + t * (ω * v)) ^ n = (0 + t * v) ^ n := by
    rw [zero_add, zero_add, show (t : ℂ) * (ω * v) = ω * (t * v) by ring, mul_pow, hωn, one_mul]
  have e4 : Ψ (e.symm (0 + t * v)) = Ψ (e.symm (0 + t * (ω * v))) := by
    have := e1.trans (e3.symm.trans e2.symm)
    exact sub_left_injective this
  have e5 := hinj ⟨p1.le, q1.2⟩ ⟨p2.le, q2.2⟩ e4
  have e6 := e.symm.injOn q1.1 q2.1 e5
  have htv : (t : ℂ) * v ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') hv0
  apply hω1
  have : (ω - 1) * (t * v) = 0 := by linear_combination -e6
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right htv)

end AKMW.Geometry

end
