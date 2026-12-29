module

public import AKMW.Lib.Assembly.Singular
public import AKMW.Lib.Geometry.LocalBranch
public import AKMW.Lib.Geometry.Uniform

/-!
# Centers at the critical distance from the tip (paper 743-776)

For arcs with `f₊(y) - f₋(y) ~ A y^m` and centers at height `y_N ~ α s_N^{1/m}`, the rescaled
droplets converge to a strip of width `A α^m`, off center by `u`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open Geometry AKMW.Limit

variable {E D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {r₀ y₀ A m α u : ℝ} {s x y : ℕ → ℝ}

/-- The height `y_N` tends to `0`, is much larger than `s_N`, and `y_N^m / s_N → α^m`. -/
theorem width_height (hm : 1 < m) (hα : 0 < α) (hs : ∀ᶠ N in atTop, 0 < s N)
    (hs0 : Tendsto s atTop (𝓝 0)) (hy : Tendsto (fun N ↦ y N / s N ^ (1 / m)) atTop (𝓝 α)) :
    (∀ᶠ N in atTop, 0 < y N) ∧ Tendsto y atTop (𝓝 0) ∧ Tendsto (fun N ↦ y N / s N) atTop atTop ∧
      Tendsto (fun N ↦ y N ^ m / s N) atTop (𝓝 (α ^ m)) := by
  have hm0 : 0 < m := by linarith
  have hsG : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hs0, hs⟩
  have hy0 : ∀ᶠ N in atTop, 0 < y N := by
    filter_upwards [hs, hy.eventually (lt_mem_nhds hα)] with N h1 h2
    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos h1 _)).1 h2
  refine ⟨hy0, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun N ↦ s N ^ (1 / m)) atTop (𝓝 0) := by
      have := hs0.rpow_const (p := 1 / m) (Or.inr (by positivity))
      rwa [Real.zero_rpow (by positivity)] at this
    have h2 := hy.mul h1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hs] with N h3
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos h3 _).ne'
  · have h1 : 1 / m - 1 < 0 := by
      rw [sub_neg, div_lt_one hm0]; exact hm
    have h2 := (hy.pos_mul_atTop hα ((tendsto_rpow_neg_nhdsGT_zero h1).comp hsG))
    refine h2.congr' ?_
    filter_upwards [hs] with N h3
    have h4 := (Real.rpow_pos_of_pos h3 (1 / m)).ne'
    simp only [Function.comp_apply]
    rw [Real.rpow_sub h3, Real.rpow_one]
    field_simp
  · have h1 := hy.rpow_const (p := m) (Or.inl hα.ne')
    refine h1.congr' ?_
    filter_upwards [hs, hy0] with N h3 h4
    rw [Real.div_rpow h4.le (Real.rpow_nonneg h3.le _), ← Real.rpow_mul h3.le,
      one_div_mul_cancel hm0.ne', Real.rpow_one]

/-- Over a window of size `s_N` at the height `y_N` a flat arc is constant up to `o(s_N)`. -/
theorem flat_window {f : ℝ → ℝ} (hf : Flat f) (hs : ∀ᶠ N in atTop, 0 < s N)
    (hs0 : Tendsto s atTop (𝓝 0)) (hy0 : Tendsto y atTop (𝓝 0))
    (hys : Tendsto (fun N ↦ y N / s N) atTop atTop) {b : ℝ}
    (hb : Tendsto (fun N ↦ (f (y N) - x N) / s N) atTop (𝓝 b)) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun N v ↦ (f (y N + s N * v) - x N) / s N) (fun _ ↦ b) atTop
      (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := hf.2 (ε / (2 * R)) (by positivity)
  have h2 : Tendsto (fun N ↦ y N + s N * R) atTop (𝓝 0) := by
    simpa using hy0.add (hs0.mul_const R)
  filter_upwards [hs, h2.eventually (gt_mem_nhds hη), hys.eventually_gt_atTop R,
    Metric.tendsto_nhds.1 hb (ε / 2) (half_pos hε)] with N a1 a2 a3 a4 v hv
  rw [lt_div_iff₀ a1] at a3
  have b1 : s N * v ≤ s N * R := by gcongr; exact hv.2
  have b2 : s N * -R ≤ s N * v := by gcongr; exact hv.1
  have b3 : 0 < s N * R := by positivity
  have b4 := h1 (y N + s N * v) ⟨by linarith, by linarith⟩ (y N) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos a1] at b4
  have b5 : ε / (2 * R) * (s N * |v|) ≤ ε / 2 * s N := by
    have : |v| ≤ R := abs_le.2 hv
    calc ε / (2 * R) * (s N * |v|) ≤ ε / (2 * R) * (s N * R) := by gcongr
      _ = ε / 2 * s N := by field_simp
  rw [dist_comm, Real.dist_eq]
  rw [Real.dist_eq] at a4
  have b6 : (f (y N + s N * v) - x N) / s N - b =
      (f (y N + s N * v) - f (y N)) / s N + ((f (y N) - x N) / s N - b) := by ring
  rw [b6]
  refine (abs_add_le _ _).trans_lt ?_
  have b7 : |(f (y N + s N * v) - f (y N)) / s N| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos a1, div_le_iff₀ a1]; exact b4.trans b5
  linarith

/-- The sides of the rescaled droplet near the critical distance: uniformly on bounded sets they
converge to the vertical lines at `± A α^m / 2 - u`. -/
theorem width_sides (hm' : Flat fm) (hp' : Flat fp) (hA : 0 < A) (hm : 1 < m) (hα : 0 < α)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    (hy : Tendsto (fun N ↦ y N / s N ^ (1 / m)) atTop (𝓝 α))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / s N) atTop (𝓝 u)) :
    ∀ R > 0, TendstoUniformlyOn (fun N v ↦ (fp (y N + s N * v) - x N) / s N)
        (fun _ ↦ A * α ^ m / 2 - u) atTop (Icc (-R) R) ∧
      TendstoUniformlyOn (fun N v ↦ (fm (y N + s N * v) - x N) / s N)
        (fun _ ↦ -(A * α ^ m / 2) - u) atTop (Icc (-R) R) := by
  obtain ⟨h1, h2, h3, h4⟩ := width_height hm hα hs hs0 hy
  have h5 : Tendsto (fun N ↦ (fp (y N) - fm (y N)) / s N) atTop (𝓝 (A * α ^ m)) := by
    have h6 := (hw.comp (tendsto_nhdsWithin_iff.2 ⟨h2, h1⟩)).mul (h4.const_mul A)
    rw [one_mul] at h6
    refine h6.congr' ?_
    filter_upwards [hs, h1] with N a1 a2
    have := (Real.rpow_pos_of_pos a2 m).ne'
    simp only [Function.comp_apply]
    field_simp
  intro R hR
  refine ⟨flat_window hp' hs hs0 h2 h3 ?_ hR, flat_window hm' hs hs0 h2 h3 ?_ hR⟩
  · exact ((h5.div_const 2).sub hx).congr fun N ↦ by ring
  · refine ((h5.div_const 2).neg.sub hx).congr fun N ↦ by ring

/-- The centers tend to the tip. -/
theorem width_center (hm' : Flat fm) (hp' : Flat fp) (hs0 : Tendsto s atTop (𝓝 0))
    (hs : ∀ᶠ N in atTop, 0 < s N) (hy1 : ∀ᶠ N in atTop, 0 < y N) (hy0 : Tendsto y atTop (𝓝 0))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / s N) atTop (𝓝 u)) :
    Tendsto (fun N ↦ (x N : ℂ) + y N * I) atTop (𝓝 0) := by
  have flat0 {f : ℝ → ℝ} (hf : Flat f) : Tendsto (fun N ↦ f (y N)) atTop (𝓝 0) := by
    obtain ⟨η, h1, h2⟩ := hf.abs_le one_pos
    refine squeeze_zero_norm' ?_ hy0
    filter_upwards [hy1, hy0.eventually (gt_mem_nhds h1)] with N a1 a2
    simpa using h2 _ ⟨a1.le, a2.le⟩
  have h1 : Tendsto x atTop (𝓝 0) := by
    have h2 := (hx.mul hs0).add (((flat0 hp').add (flat0 hm')).div_const 2)
    rw [mul_zero, add_zero, zero_div, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hs] with N a1
    field_simp
    ring
  have h3 := ((continuous_ofReal.tendsto 0).comp h1).add
    (((continuous_ofReal.tendsto 0).comp hy0).mul_const I)
  simpa using h3

/-- The rescaled droplets at the critical distance converge to the strip of width `A α^m`,
off center by `u`. -/
theorem width_strip (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hA : 0 < A) (hm : 1 < m)
    (hα : 0 < α) (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    (hy : Tendsto (fun N ↦ y N / s N ^ (1 / m)) atTop (𝓝 α))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / s N) atTop (𝓝 u))
    {θ : ℝ} (hθ : exp (θ * I) = τ) :
    Tendsto (fun N ↦ p + τ * (x N + y N * I)) atTop (𝓝 p) ∧
    ConvergesInArea (fun N ↦ rescaledSet D (p + τ * (x N + y N * I)) (s N) θ)
      (strip (Icc (-(A * α ^ m / 2) - u) (A * α ^ m / 2 - u))) := by
  obtain ⟨-, -, r₀, -, h⟩ := exists_localBranch hD hB
  obtain ⟨h1, h2, h3, -⟩ := width_height hm hα hs hs0 hy
  have hc := width_center h.flat_left h.flat_right hs0 hs h1 h2 hx
  refine ⟨by simpa using (hc.const_mul τ).const_add p, ?_⟩
  set b₁ := -(A * α ^ m / 2) - u with hb₁
  set b₂ := A * α ^ m / 2 - u with hb₂
  set g : ℂ → ℝ := fun z ↦ max (b₁ - z.re) (z.re - b₂) with hg
  have hgc : Continuous g := by fun_prop
  have hS : strip (Icc b₁ b₂) = {z | g z ≤ 0} := by
    ext z
    change z.re ∈ Icc b₁ b₂ ↔ max (b₁ - z.re) (z.re - b₂) ≤ 0
    rw [max_le_iff, sub_nonpos, sub_nonpos]; rfl
  have key : AgreeAway atTop (fun N ↦ rescaledSet D (p + τ * (x N + y N * I)) (s N) θ) g := by
    intro R hR ε hε
    obtain ⟨k1, k2⟩ := width_sides h.flat_left h.flat_right hA hm hα hw hs hs0 hy hx R hR
    have k3 : Tendsto (fun N ↦ ‖(x N : ℂ) + y N * I‖ + s N * R) atTop (𝓝 0) := by
      simpa using hc.norm.add (hs0.mul_const R)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 k1 ε hε,
      Metric.tendstoUniformlyOn_iff.1 k2 ε hε, hs, k3.eventually (gt_mem_nhds h.pos),
      h3.eventually_gt_atTop R] with N c1 c2 c3 c4 c5 z hz
    have hv : z.im ∈ Icc (-R) R := abs_le.1 ((abs_im_le_norm z).trans hz)
    have d1 := abs_lt.1 (Real.dist_eq _ _ ▸ c1 z.im hv)
    have d2 := abs_lt.1 (Real.dist_eq _ _ ▸ c2 z.im hv)
    set w : ℂ := (x N : ℂ) + y N * I + s N * z with hwdef
    have hre : w.re = x N + s N * z.re := by simp [hwdef]
    have him : w.im = y N + s N * z.im := by simp [hwdef]
    have hn : ‖w‖ < r₀ := by
      refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ c4)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c3.le]
      gcongr
    have hi : 0 < w.im := by
      rw [lt_div_iff₀ c3] at c5
      have : s N * -R ≤ s N * z.im := by gcongr; exact hv.1
      rw [him]; linarith
    have hmem : z ∈ rescaledSet D (p + τ * (x N + y N * I)) (s N) θ ↔
        (fm (y N + s N * z.im) - x N) / s N ≤ z.re ∧
          z.re ≤ (fp (y N + s N * z.im) - x N) / s N := by
      have e1 : chart (p + τ * (x N + y N * I)) (s N) θ z = p + τ * w := by
        rw [chart, hθ, hwdef]; ring
      change chart _ _ _ _ ∈ D ↔ _
      rw [e1, div_le_iff₀ c3, le_div_iff₀ c3]
      refine (h.mem_iff_of_pos hn hi).trans ?_
      rw [him, hre]
      constructor <;> rintro ⟨e2, e3⟩ <;> constructor <;> linarith
    rw [hmem]
    constructor
    · intro hle
      obtain ⟨e2, e3⟩ := max_le_iff.1 hle
      constructor <;> linarith only [d1.1, d1.2, d2.1, d2.2, e2, e3, hb₁, hb₂]
    · rintro hge ⟨e2, e3⟩
      rcases le_max_iff.1 hge with e4 | e4 <;>
        linarith only [d1.1, d1.2, d2.1, d2.2, e2, e3, e4, hb₁, hb₂]
  rw [hS]
  refine fun R ↦ key.tendsto_area hgc (measure_mono_null
    (t := {z : ℂ | z.re = b₁} ∪ {z : ℂ | z.re = b₂}) (fun z hz ↦ ?_)
    (measure_union_null (area_re_eq b₁) (area_re_eq b₂))) R
  have hz : max (b₁ - z.re) (z.re - b₂) = 0 := hz
  rcases max_choice (b₁ - z.re) (z.re - b₂) with e | e
  · left; change z.re = b₁; linarith
  · right; change z.re = b₂; linarith

variable {Q : ℂ → EReal} {σ : Measure ℂ}

/-- C1 (749-757): the limit at the critical distance from the tip. -/
theorem width {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hA : 0 < A) (hm : 1 < m) (hα : 0 < α)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    (hy : Tendsto (fun N ↦ y N / scale (fieldLap Q p) N ^ (1 / m)) atTop (𝓝 α))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / scale (fieldLap Q p) N)
      atTop (𝓝 u))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf))
    {θ : ℝ} (hθ : exp (θ * I) = τ) :
    let S := Icc (-(A * α ^ m / 2) - u) (A * α ^ m / 2 - u)
    let a := fun N ↦ p + τ * (x N + y N * I)
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) a (fun N ↦ scale (fieldLap Q p) N) (fun _ ↦ θ)
      (Kker S lamInf) {_z | lamInf ≠ ⊤} := by
  intro S a
  obtain ⟨h1, h2⟩ := width_strip (isClosed_droplet (hset.imp id And.left)) hB hA hm hα hw
    (eventually_scale_pos hc) (tendsto_scale hc) hy hx hθ
  have h3 : 0 < A * α ^ m := mul_pos hA (Real.rpow_pos_of_pos hα m)
  exact local_area_universality_along (n := id) hset hp hc tendsto_id h1 _
    ⟨isClosed_Icc, ordConnected_Icc, by
      rw [interior_Icc]; exact nonempty_Ioo.2 (by linarith)⟩ h2 hpos hlam

end AKMW.Assembly

end
