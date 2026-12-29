module

public import AKMW.Lib.Examples.CuspDomain
public import AKMW.Defs.IsConformalCusp
public import TauCeti.Analysis.Complex.Conformal.Caratheodory
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The deltoid has a conformal cusp at `3/2`

A conformal map of the half-plane onto the outside domain extends to the boundary by
Carathéodory's theorem, is pulled back by the exterior map `φ` of the deltoid to a map with values
of modulus one on the real axis, and continues by Schwarz reflection; `φ'(1) = 0`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

theorem continuousOn_invFunOn_of_isCompact {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ}
    (hf : ContinuousOn f K) (hinj : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC ↦
    ⟨f '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn
      (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at h1
    exact ⟨mem_image_of_mem f ⟨hx, h1⟩, mem_image_of_mem f hx⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, -⟩
    refine ⟨?_, mem_image_of_mem f hx⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx]
    exact hxC

/-! ### The Cayley transform -/

theorem I_add_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : I + z ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  rw [add_im, I_im, zero_im] at h'
  linarith

theorem norm_cayley_sq (z : ℂ) :
    ‖I + z‖ ^ 2 - ‖I - z‖ ^ 2 = 4 * z.im := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, I_re, I_im]
  ring

theorem norm_cayley_le {z : ℂ} (hz : 0 ≤ z.im) : ‖(I - z) / (I + z)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 (I_add_ne_zero hz))]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have := norm_cayley_sq z
  linarith

theorem norm_cayley_lt {z : ℂ} (hz : 0 < z.im) : ‖(I - z) / (I + z)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (I_add_ne_zero hz.le))]
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have := norm_cayley_sq z
  linarith

theorem one_add_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  rw [show w = -1 by linear_combination h, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

theorem im_cayley_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (I * (1 - w) / (1 + w)).im := by
  have h0 := one_add_ne_zero_of_norm_lt hw
  have h1 : w.re ^ 2 + w.im ^ 2 < 1 := by
    have h := pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
    rw [Complex.sq_norm, normSq_apply] at h
    linarith
  rw [mul_div_assoc, I_mul_im, div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 h0)
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]
  linarith

theorem cayley_cayley {z : ℂ} (hz : 0 ≤ z.im) :
    I * (1 - (I - z) / (I + z)) / (1 + (I - z) / (I + z)) = z := by
  have h := I_add_ne_zero hz
  have h1 : 1 - (I - z) / (I + z) = 2 * z / (I + z) := by field_simp; ring
  have h2 : 1 + (I - z) / (I + z) = 2 * I / (I + z) := by field_simp; ring
  rw [h1, h2]
  have := I_ne_zero
  field_simp

theorem cayley_cayley' {w : ℂ} (hw : 1 + w ≠ 0) :
    (I - I * (1 - w) / (1 + w)) / (I + I * (1 - w) / (1 + w)) = w := by
  have h1 : I - I * (1 - w) / (1 + w) = 2 * I * w / (1 + w) := by field_simp; ring
  have h2 : I + I * (1 - w) / (1 + w) = 2 * I / (1 + w) := by field_simp; ring
  rw [h1, h2]
  have := I_ne_zero
  field_simp

/-! ### The exterior map -/

theorem cuspPhi_one : cuspPhi 1 = 3 / 2 := by
  rw [cuspPhi]; norm_num

theorem mem_image_cuspPhi {z : ℂ} (hF : 0 ≤ cuspF z) (hz : ‖z‖ ≤ 2) :
    z ∈ cuspPhi '' {ξ : ℂ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3} := by
  rcases hF.lt_or_eq with h | h
  · have h' : z ∈ cuspPhi '' {ξ : ℂ | 1 < ‖ξ‖} := by rw [cuspPhi_image_ext]; exact h
    obtain ⟨ξ, hξ, rfl⟩ := h'
    have hξ : 1 < ‖ξ‖ := hξ
    refine ⟨ξ, ⟨hξ.le, ?_⟩, rfl⟩
    have h1 : ‖ξ⁻¹ ^ 2 / 2‖ ≤ 1 / 2 := by
      rw [norm_div, norm_pow, norm_inv, RCLike.norm_ofNat]
      have h2 : ‖ξ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ.le
      have h3 : ‖ξ‖⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (norm_nonneg _)) h2
      linarith
    have h4 := norm_sub_le (cuspPhi ξ) (ξ⁻¹ ^ 2 / 2)
    rw [show cuspPhi ξ - ξ⁻¹ ^ 2 / 2 = ξ by rw [cuspPhi]; ring] at h4
    linarith
  · have h' : z ∈ cuspG '' closedBall 0 1 := by
      rw [← deltoid_eq_image, deltoid_eq]
      exact h.symm.le
    obtain ⟨a, ha, rfl⟩ := h'
    rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with ha1 | ha1
    · exact absurd h.symm (cuspF_cuspG_neg ha1).ne
    · exact ⟨a, ⟨ha1.ge, ha1.le.trans (by norm_num)⟩, cuspPhi_eq_cuspG ha1⟩

theorem cuspF_cuspPhi_eq_zero_iff {ξ : ℂ} (hξ : 1 ≤ ‖ξ‖) : cuspF (cuspPhi ξ) = 0 ↔ ‖ξ‖ = 1 := by
  constructor
  · intro h
    refine (hξ.lt_or_eq.resolve_left fun h1 ↦ ?_).symm
    exact (cuspF_cuspPhi_pos h1).ne' h
  · intro h
    rw [cuspPhi_eq_cuspG h, cuspF_cuspG_circle h]

/-! ### The conformal map -/

theorem cuspF_pos_of_mem_cuspU {z : ℂ} (hz : z ∈ cuspU) : 0 < cuspF z := by
  refine lt_of_not_ge fun h ↦ hz.2 ?_
  rw [deltoid_eq]
  exact h

theorem cusp_continuation {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ {z | 0 < z.im})
    (hinj : InjOn Φ {z | 0 < z.im}) (himg : Φ '' {z | 0 < z.im} = cuspU)
    (hlim : Tendsto Φ (𝓝[{z | 0 < z.im}] 0) (𝓝 (3 / 2))) :
    ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ (∀ᶠ z in 𝓝 0, 0 < z.im → Ψ z = Φ z) ∧ deriv Ψ 0 = 0 := by
  set H : Set ℂ := {z | 0 < z.im} with hH
  set Hc : Set ℂ := {z | 0 ≤ z.im} with hHc
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hHH : H ⊆ Hc := fun z hz ↦ le_of_lt (show 0 < z.im from hz)
  have hne : ∀ x : ℂ, x.im = 0 → (𝓝[H] x).NeBot := fun x hx ↦ by
    rw [← mem_closure_iff_nhdsWithin_neBot, hH, Complex.closure_setOfPred_lt_im]
    exact hx.ge
  -- the map on the disc and its continuous extension
  set c : ℂ → ℂ := fun w ↦ I * (1 - w) / (1 + w) with hc
  set e : ℂ → ℂ := fun z ↦ (I - z) / (I + z) with he
  set f : ℂ → ℂ := Φ ∘ c with hf
  have hcH : MapsTo c (ball 0 1) H := fun w hw ↦ im_cayley_pos (mem_ball_zero_iff.1 hw)
  have hfd : DifferentiableOn ℂ f (ball 0 1) := by
    refine hd.comp ?_ hcH
    refine ((differentiableOn_const I).mul ((differentiableOn_const 1).sub differentiableOn_id)).div
      ((differentiableOn_const 1).add differentiableOn_id) fun w hw ↦ ?_
    exact one_add_ne_zero_of_norm_lt (mem_ball_zero_iff.1 hw)
  have hfi : InjOn f (ball 0 1) := by
    intro a ha b hb h
    have h' := hinj (hcH ha) (hcH hb) h
    have h'' := congrArg e h'
    simp only [he, hc] at h''
    rwa [cayley_cayley' (one_add_ne_zero_of_norm_lt (mem_ball_zero_iff.1 ha)),
      cayley_cayley' (one_add_ne_zero_of_norm_lt (mem_ball_zero_iff.1 hb))] at h''
  have hfimg : f '' ball 0 1 = cuspU := by
    rw [hf, image_comp]
    have h : c '' ball 0 1 = H := by
      refine Subset.antisymm hcH.image_subset fun z hz ↦ ?_
      exact ⟨e z, mem_ball_zero_iff.2 (norm_cayley_lt hz), cayley_cayley (hHH hz)⟩
    rw [h, himg]
  have hfb : Bornology.IsBounded (f '' ball 0 1) := by
    rw [hfimg]; exact isJordanDomain_cuspU.bounded
  have : LocallyConnectedSpace (frontier (f '' ball 0 1)) := by
    rw [hfimg]; exact isJordanDomain_cuspU.jordan.locallyConnectedSpace
  obtain ⟨F, hFc, hFf⟩ :=
    TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier hfd hfi hfb
  -- the boundary values on the half-plane
  set Φb : ℂ → ℂ := F ∘ e with hΦb
  have hec : ContinuousOn e Hc :=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      fun z hz ↦ I_add_ne_zero hz
  have hΦbc : ContinuousOn Φb Hc :=
    hFc.comp hec fun z hz ↦ mem_closedBall_zero_iff.2 (norm_cayley_le hz)
  have hΦbeq : EqOn Φb Φ H := by
    intro z hz
    have h1 : e z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_cayley_lt hz)
    change F (e z) = Φ z
    rw [hFf h1]
    exact congrArg Φ (cayley_cayley (hHH hz))
  have hΦbt : ∀ x : ℂ, x.im = 0 → Tendsto Φ (𝓝[H] x) (𝓝 (Φb x)) := by
    intro x hx
    have h := (hΦbc x (show 0 ≤ x.im from hx.ge)).mono hHH
    exact h.tendsto.congr' (hΦbeq.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hΦb0 : Φb 0 = 3 / 2 := by
    have := hne 0 zero_im
    exact tendsto_nhds_unique (hΦbt 0 zero_im) hlim
  have hmemU : ∀ z ∈ H, Φ z ∈ cuspU := fun z hz ↦ himg ▸ mem_image_of_mem Φ hz
  have hcl : ∀ z ∈ Hc, Φb z ∈ closure cuspU := by
    intro z (hz : 0 ≤ z.im)
    rcases hz.lt_or_eq with h | h
    · rw [hΦbeq h]; exact subset_closure (hmemU z h)
    · have := hne z h.symm
      exact mem_closure_of_tendsto (hΦbt z h.symm)
        (eventually_mem_nhdsWithin.mono fun w hw ↦ hmemU w hw)
  have hbdry : ∀ x : ℂ, x.im = 0 → Φb x ∉ cuspU := by
    intro x hx hU
    rw [← himg] at hU
    obtain ⟨z0, hz0, h0⟩ := hU
    have hz0' : 0 < z0.im := hz0
    have han : AnalyticAt ℂ Φ z0 := (hd.analyticOnNhd hHo) z0 hz0
    set V : Set ℂ := ball z0 (z0.im / 2) with hV
    have hVH : ∀ z ∈ V, z0.im / 2 < z.im := by
      intro z hz
      rw [hV, mem_ball, dist_eq_norm] at hz
      have h1 := (abs_im_le_norm (z - z0)).trans_lt hz
      rw [sub_im] at h1
      linarith [(abs_lt.1 h1).1]
    have hVH' : V ⊆ H := fun z hz ↦ show 0 < z.im by linarith [hVH z hz]
    have hVn : V ∈ 𝓝 z0 := ball_mem_nhds _ (half_pos hz0')
    rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
    · have h7 : ∀ᶠ z in 𝓝 z0, z ∈ H := hHo.mem_nhds hz0
      have h1 : ∀ᶠ z in 𝓝[≠] z0, (Φ z = Φ z0 ∧ z ∈ H) ∧ z ≠ z0 :=
        ((hconst.and h7).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨z, ⟨h2, h3⟩, h4⟩ := h1.exists
      exact h4 (hinj h3 hz0 h2)
    · have h1 : Φ '' V ∈ 𝓝 (Φb x) := by
        rw [← h0]
        exact hopen (image_mem_map hVn)
      have := hne x hx
      have h2 : ∀ᶠ z in 𝓝[H] x, Φ z ∈ Φ '' V := (hΦbt x hx).eventually_mem h1
      have h3 : ∀ᶠ z in 𝓝[H] x, z.im < z0.im / 2 := by
        refine (continuous_im.continuousAt.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
        rw [hx]; exact half_pos hz0'
      obtain ⟨z, ⟨⟨w, hw, hwz⟩, h4⟩, h5⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
      have h6 := hinj (hVH' hw) h5 hwz
      rw [h6] at hw
      linarith [hVH z hw]
  -- pull back by the exterior map
  set K : Set ℂ := {ξ : ℂ | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3} with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun ξ hξ ↦ ?_
    exact mem_closedBall_zero_iff.2 hξ.2
  have hKinj : InjOn cuspPhi K := injOn_cuspPhi.mono fun ξ hξ ↦ hξ.1
  have hKcont : ContinuousOn cuspPhi K := continuousOn_cuspPhi.mono fun ξ hξ ↦
    norm_pos_iff.1 (one_pos.trans_le hξ.1)
  set v : ℂ → ℂ := Function.invFunOn cuspPhi K with hv
  have hvc : ContinuousOn v (cuspPhi '' K) := continuousOn_invFunOn_of_isCompact hKc hKcont hKinj
  have hvK : ∀ w ∈ cuspPhi '' K, v w ∈ K ∧ cuspPhi (v w) = w := fun w hw ↦
    ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z ∈ Hc, ‖z‖ < δ → Φb z ∈ ball (3 / 2 : ℂ) cuspR := by
    have h := (hΦbc 0 (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl)).tendsto
    rw [hΦb0] at h
    have h' := h.eventually_mem (ball_mem_nhds (3 / 2 : ℂ) cuspR_pos)
    obtain ⟨δ, hδ, h''⟩ := Metric.mem_nhdsWithin_iff.1 h'
    exact ⟨δ, hδ, fun z hz hzδ ↦ h'' ⟨mem_ball_zero_iff.2 hzδ, hz⟩⟩
  set W : Set ℂ := Hc ∩ ball 0 δ with hW
  have hnorm2 : ∀ w ∈ ball (3 / 2 : ℂ) cuspR, ‖w‖ < 2 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := norm_le_norm_add_norm_sub' w (3 / 2)
    rw [show ‖(3 / 2 : ℂ)‖ = 3 / 2 by rw [norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]] at h1
    linarith [cuspR_lt]
  have hF0 : ∀ w ∈ closure cuspU, 0 ≤ cuspF w := fun w hw ↦
    closure_minimal (fun z hz ↦ (cuspF_pos_of_mem_cuspU hz).le)
      (isClosed_le continuous_const continuous_cuspF) hw
  have hWimg : MapsTo Φb W (cuspPhi '' K) := fun z hz ↦
    mem_image_cuspPhi (hF0 _ (hcl z hz.1))
      (hnorm2 _ (hball z hz.1 (mem_ball_zero_iff.1 hz.2))).le
  set ψ : ℂ → ℂ := v ∘ Φb with hψ
  have hψc : ContinuousOn ψ W := hvc.comp (hΦbc.mono inter_subset_left) hWimg
  have hψ0 : ψ 0 = 1 := by
    change v (Φb 0) = 1
    rw [hΦb0, ← cuspPhi_one]
    exact hKinj.leftInvOn_invFunOn ⟨norm_one.ge, by norm_num⟩
  have hψd : ∀ z ∈ H ∩ ball 0 δ, DifferentiableAt ℂ ψ z := by
    rintro z ⟨hz, hzδ⟩
    have hzW : z ∈ W := ⟨hHH hz, hzδ⟩
    have hΦz : Φ z ∈ cuspU := hmemU z hz
    have hb : Φb z = Φ z := hΦbeq hz
    set O : Set ℂ := {w | 0 < cuspF w} ∩ ball 0 2 with hO
    have hOo : IsOpen O := (isOpen_lt continuous_const continuous_cuspF).inter isOpen_ball
    have hOK : O ⊆ cuspPhi '' K := fun w hw ↦
      mem_image_cuspPhi (le_of_lt hw.1) (mem_ball_zero_iff.1 hw.2).le
    have hzO : Φ z ∈ O := by
      refine ⟨cuspF_pos_of_mem_cuspU hΦz, mem_ball_zero_iff.2 (hnorm2 _ ?_)⟩
      exact hΦz.1
    have h1 := hvK _ (hOK hzO)
    have h2 : 1 < ‖v (Φ z)‖ := by
      refine h1.1.1.lt_of_ne fun h ↦ ?_
      have h3 := (cuspF_cuspPhi_eq_zero_iff h1.1.1).2 h.symm
      rw [h1.2] at h3
      exact (cuspF_pos_of_mem_cuspU hΦz).ne' h3
    have h3 : 1 - (v (Φ z))⁻¹ ^ 3 ≠ 0 := by
      intro h
      have h4 := congrArg norm (sub_eq_zero.1 h)
      rw [norm_one, norm_pow, norm_inv] at h4
      exact (pow_lt_one₀ (inv_nonneg.2 (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h2)
        three_ne_zero).ne' h4
    have h4 : HasDerivAt v (1 - (v (Φ z))⁻¹ ^ 3)⁻¹ (Φ z) :=
      HasDerivAt.of_local_left_inverse (hvc.continuousAt
        (mem_of_superset (hOo.mem_nhds hzO) hOK))
        (hasStrictDerivAt_cuspPhi (norm_pos_iff.1 (one_pos.trans h2))).hasDerivAt h3
        (mem_of_superset (hOo.mem_nhds hzO) fun w hw ↦ (hvK w (hOK hw)).2)
    have h5 : DifferentiableAt ℂ Φ z := hd.differentiableAt (hHo.mem_nhds hz)
    have h6 : ψ =ᶠ[𝓝 z] v ∘ Φ := by
      filter_upwards [hHo.mem_nhds hz] with w hw
      exact congrArg v (hΦbeq hw)
    exact (h4.differentiableAt.comp z h5).congr_of_eventuallyEq h6
  have hψ1 : ∀ x ∈ W, x.im = 0 → ‖ψ x‖ = 1 := by
    intro x hx hxim
    have h1 := hvK _ (hWimg hx)
    refine (cuspF_cuspPhi_eq_zero_iff h1.1.1).1 ?_
    rw [h1.2]
    refine le_antisymm ?_ (hF0 _ (hcl x hx.1))
    have h2 : Φb x ∈ deltoid := by
      by_contra h
      exact hbdry x hxim ⟨hball x hx.1 (mem_ball_zero_iff.1 hx.2), h⟩
    rw [deltoid_eq] at h2
    exact h2
  -- the logarithm and its reflection
  obtain ⟨δ', hδ', hδ'δ, hnear⟩ : ∃ δ' > 0, δ' ≤ δ ∧ ∀ z ∈ Hc, ‖z‖ < δ' → ‖ψ z - 1‖ < 1 / 2 := by
    have h := (hψc 0 ⟨(show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl),
      mem_ball_self hδ⟩).tendsto
    rw [hψ0] at h
    have h' := h.eventually_mem (ball_mem_nhds (1 : ℂ) (half_pos one_pos))
    obtain ⟨ε, hε, h''⟩ := Metric.mem_nhdsWithin_iff.1 h'
    refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _, fun z hz hzε ↦ ?_⟩
    have h3 : ψ z ∈ ball (1 : ℂ) (1 / 2) := h'' ⟨mem_ball_zero_iff.2
      (hzε.trans_le (min_le_left _ _)), hz, mem_ball_zero_iff.2 (hzε.trans_le (min_le_right _ _))⟩
    rwa [mem_ball, dist_eq_norm] at h3
  have hslit : ∀ z ∈ Hc, ‖z‖ < δ' → ψ z ∈ slitPlane := by
    intro z hz hzδ
    refine Or.inl ?_
    have h1 := (abs_re_le_norm (ψ z - 1)).trans_lt (hnear z hz hzδ)
    rw [sub_re, one_re] at h1
    linarith [(abs_lt.1 h1).1]
  set g : ℂ → ℂ := fun z ↦ I * log (ψ z) with hg
  set Ω : Set ℂ := ball 0 δ' with hΩ
  have hΩW : ∀ z ∈ Ω, 0 ≤ z.im → z ∈ W := fun z hz hzi ↦
    ⟨hzi, ball_subset_ball hδ'δ hz⟩
  have hgc : ContinuousOn g (Ω ∩ {z | 0 ≤ z.im}) :=
    continuousOn_const.mul ((hψc.mono (show Ω ∩ {z | 0 ≤ z.im} ⊆ W from
      fun z hz ↦ hΩW z hz.1 hz.2)).clog fun z hz ↦
      hslit z hz.2 (mem_ball_zero_iff.1 hz.1))
  have hgd : DifferentiableOn ℂ g (Ω ∩ {z | 0 < z.im}) := by
    rintro z ⟨hz, hzi⟩
    have h1 := hψd z ⟨hzi, ball_subset_ball hδ'δ hz⟩
    exact ((differentiableAt_const I).mul
      (DifferentiableAt.clog h1 (hslit z (hHH hzi) (mem_ball_zero_iff.1 hz)))).differentiableWithinAt
  have hgr : ∀ z ∈ Ω, z.im = 0 → (g z).im = 0 := by
    intro z hz hzi
    change (I * log (ψ z)).im = 0
    rw [I_mul_im, log_re, hψ1 z (hΩW z hz hzi.ge) hzi, Real.log_one]
  set G : ℂ → ℂ := TauCeti.schwarzReflection g with hG
  have hGd : DifferentiableOn ℂ G Ω := by
    refine TauCeti.differentiableOn_schwarzReflection_of_symmetric isOpen_ball (fun z hz ↦ ?_) hgc
      hgd hgr
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_conj]
  have hΩ0 : Ω ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hδ'
  have hG0 : G 0 = 0 := by
    rw [hG, TauCeti.schwarzReflection_def, ite_eq_left (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl)]
    change I * log (ψ 0) = 0
    rw [hψ0, log_one, mul_zero]
  have hGa : AnalyticAt ℂ G 0 := hGd.analyticAt hΩ0
  set E : ℂ → ℂ := fun z ↦ Complex.exp (-I * G z) with hE
  have hE0 : E 0 = 1 := by simp only [hE, hG0, mul_zero, Complex.exp_zero]
  have hEa : AnalyticAt ℂ E 0 := (analyticAt_const.mul hGa).cexp
  have hφa : AnalyticAt ℂ cuspPhi 1 := by
    have h : AnalyticAt ℂ (fun ξ : ℂ ↦ ξ + ξ⁻¹ ^ 2 / 2) 1 :=
      analyticAt_id.add (((analyticAt_id.inv one_ne_zero).pow 2).div_const)
    exact h
  have hφd : HasDerivAt cuspPhi 0 (E 0) := by
    rw [hE0]
    refine (hasStrictDerivAt_cuspPhi one_ne_zero).hasDerivAt.congr_deriv ?_
    norm_num
  refine ⟨cuspPhi ∘ E, (hE0.symm ▸ hφa : AnalyticAt ℂ cuspPhi (E 0)).comp hEa, ?_, ?_⟩
  · filter_upwards [hΩ0] with z hz hzi
    have hzi' : 0 ≤ z.im := hzi.le
    have hzW := hΩW z hz hzi'
    have h1 : G z = I * log (ψ z) := by
      rw [hG, TauCeti.schwarzReflection_def, ite_eq_left hzi']
    have h2 : ψ z ≠ 0 := slitPlane_ne_zero (hslit z hzi' (mem_ball_zero_iff.1 hz))
    have h3 : E z = ψ z := by
      simp only [hE, h1]
      rw [show -I * (I * log (ψ z)) = log (ψ z) by
        linear_combination (-log (ψ z)) * I_sq, exp_log h2]
    change cuspPhi (E z) = Φ z
    rw [h3, ← hΦbeq hzi]
    exact (hvK _ (hWimg hzW)).2
  · have h := hφd.comp 0 hEa.differentiableAt.hasDerivAt
    rw [zero_mul] at h
    exact h.deriv

theorem isConformalCusp_deltoid : IsConformalCusp deltoid (3 / 2) :=
  ⟨tip_mem_frontier, cuspR, cuspR_pos, isJordanDomain_cuspU,
    fun _ hd hinj himg hlim ↦ cusp_continuation hd hinj himg hlim⟩

end AKMW.Examples

end
