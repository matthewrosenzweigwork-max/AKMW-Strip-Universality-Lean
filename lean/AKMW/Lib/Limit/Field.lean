module

public import AKMW.Lib.Limit.Chart
public import AKMW.Lib.Limit.Taylor
public import AKMW.Defs.Scale
public import AKMW.Defs.VN
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The field in microscopic coordinates (958-970)

`V_N → |z|²` locally uniformly.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {U : Set ℂ} {p : ℂ}

theorem scale_pos {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) : 0 < scale c N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold scale; positivity

theorem scale_nonneg (c : ℝ) (N : ℕ) : 0 ≤ scale c N := by unfold scale; positivity

theorem mul_scale_sq {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) : N * scale c N ^ 2 = c⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]; field_simp

theorem tendsto_scale {c : ℝ} (hc : 0 < c) : Tendsto (scale c) atTop (𝓝 0) := by
  unfold scale
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_natCast_atTop_atTop.atTop_mul_const hc

/-- The remainder of `V_N` at a fixed `N`. -/
theorem abs_VN_sub_le (hU : IsC2On Q U) (N : ℕ) {a : ℂ} {r ε : ℝ} (hr : ball a r ⊆ U)
    (h : ∀ w ∈ ball a r, ‖fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w -
      fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) a‖ ≤ ε)
    {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) {z : ℂ} (hz : s * ‖z‖ < r) :
    |VN Q N a s θ z - N * s ^ 2 * (fieldLap Q a * ‖z‖ ^ 2)| ≤ N * s ^ 2 * (ε * ‖z‖ ^ 2) := by
  set f : ℂ → ℝ := fun z ↦ (Q z).toReal with hf
  set k : ℂ := s * exp (θ * I) * z with hk
  have hkn : ‖k‖ = s * ‖z‖ := by
    rw [hk, norm_mul, norm_mul, norm_exp_mul_I, Complex.norm_real, Real.norm_of_nonneg hs, mul_one]
  have ha : a ∈ U := hr (mem_ball_self ((mul_nonneg hs (norm_nonneg z)).trans_lt hz))
  have hT := taylor_two (f := f) (fun w hw ↦ hU.contDiffAt (hr hw)) h (k := k) (by rwa [hkn])
  have hsymm : fderiv ℝ (fderiv ℝ f) a 1 I = fderiv ℝ (fderiv ℝ f) a I 1 :=
    ((hU.contDiffAt ha).isSymmSndFDerivAt (by simp)).eq 1 I
  rw [linear_eq_re (fderiv ℝ f a) k, quadratic_eq_re _ hsymm k, ← dz_fieldC hU ha,
    ← dz_dz_fieldC hU ha, ← fieldLap_eq, hkn] at hT
  have hH : 2 * (HN Q N a s θ z).re =
      N * (f a + 2 * (dz (fieldC Q) a * k).re + (dz (dz (fieldC Q)) a * k ^ 2).re) := by
    have : HN Q N a s θ z = ((N : ℝ) : ℂ) * (((f a / 2 : ℝ) : ℂ) + dz (fieldC Q) a * k +
        ((1 / 2 : ℝ) : ℂ) * (dz (dz (fieldC Q)) a * k ^ 2)) := by
      rw [HN, hk, fieldC, hf]; push_cast; ring
    rw [this, re_ofReal_mul, add_re, add_re, re_ofReal_mul, ofReal_re]; ring
  have hc : chart a s θ z = a + k := rfl
  have e : VN Q N a s θ z - N * s ^ 2 * (fieldLap Q a * ‖z‖ ^ 2) =
      N * (f (a + k) - f a - 2 * (dz (fieldC Q) a * k).re -
        ((dz (dz (fieldC Q)) a * k ^ 2).re + fieldLap Q a * (s * ‖z‖) ^ 2)) := by
    rw [VN, hH, hc]; ring
  rw [e, abs_mul, Nat.abs_cast]
  calc _ ≤ N * (ε * (s * ‖z‖) ^ 2) := by gcongr
    _ = _ := by ring

/-- N39 (958-970), along particle numbers `n j → ∞`. -/
theorem VN_tendsto_along (hU : IsC2On Q U) (hp : p ∈ U) (hc : 0 < fieldLap Q p)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) :
    TendstoLocallyUniformly (fun j ↦ VN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j))
      (fun z ↦ ‖z‖ ^ 2) atTop := by
  set c := fieldLap Q p with hcdef
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  set ε : ℝ := η * c / (4 * R ^ 2) with hεd
  have hε : 0 < ε := by positivity
  set F := fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)
  have hF : ContinuousAt F p := (continuousOn_fderiv2 hU).continuousAt (hU.1.mem_nhds hp)
  have hL : ContinuousAt (fieldLap Q) p := (continuousOn_fieldLap hU).continuousAt (hU.1.mem_nhds hp)
  obtain ⟨r₁, hr₁, h₁⟩ := (Metric.continuousAt_iff (f := F) (a := p)).1 hF (ε / 2) (by positivity)
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.1 hU.1 p hp
  set r := min r₁ r₂ / 2
  have hr : 0 < r := by positivity
  have e1 : ∀ᶠ j in atTop, dist (a j) p < r := Metric.tendsto_nhds.1 ha r hr
  have e2 : ∀ᶠ j in atTop, dist (fieldLap Q (a j)) c < ε :=
    Metric.tendsto_nhds.1 (hL.tendsto.comp ha) ε hε
  have e3 : ∀ᶠ j in atTop, scale c (n j) * R < r := by
    have : Tendsto (fun j ↦ scale c (n j) * R) atTop (𝓝 0) := by
      simpa using ((tendsto_scale hc).comp hn).mul_const R
    exact this.eventually_lt_const hr
  filter_upwards [e1, e2, e3, hn.eventually (eventually_gt_atTop 0)] with j h1 h2 h3 hN z hz
  have hsub : ∀ w ∈ ball (a j) r, dist w p < min r₁ r₂ := fun w hw ↦ by
    have := dist_triangle w (a j) p
    have := mem_ball.1 hw
    have : r + r = min r₁ r₂ := by simp only [r]; ring
    linarith
  have hosc : ∀ w ∈ ball (a j) r, ‖F w - F (a j)‖ ≤ ε := fun w hw ↦ by
    have hw' := h₁ ((hsub w hw).trans_le (min_le_left _ _))
    have ha' := h₁ ((hsub (a j) (mem_ball_self hr)).trans_le (min_le_left _ _))
    refine (dist_eq_norm (F w) (F (a j))).symm.le.trans ?_
    have := dist_triangle_right (F w) (F (a j)) (F p)
    linarith
  have hs := scale_nonneg c (n j)
  have hzR := hR z hz
  have hz' : scale c (n j) * ‖z‖ < r := (mul_le_mul_of_nonneg_left hzR hs).trans_lt h3
  have hV := abs_VN_sub_le hU (n j) (fun w hw ↦ h₂ ((hsub w hw).trans_le (min_le_right _ _)))
    hosc hs (θ j) hz'
  rw [mul_scale_sq hc hN] at hV
  rw [Real.dist_eq] at h2 ⊢
  have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 := by gcongr
  have a1 : |c⁻¹ * (fieldLap Q (a j) * ‖z‖ ^ 2) - ‖z‖ ^ 2| ≤ c⁻¹ * (ε * ‖z‖ ^ 2) := by
    have : c⁻¹ * (fieldLap Q (a j) * ‖z‖ ^ 2) - ‖z‖ ^ 2 =
        c⁻¹ * ((fieldLap Q (a j) - c) * ‖z‖ ^ 2) := by field_simp
    rw [this, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hc), abs_of_nonneg (sq_nonneg ‖z‖)]
    gcongr
  have a2 : c⁻¹ * (ε * ‖z‖ ^ 2) ≤ η / 4 := by
    calc _ ≤ c⁻¹ * (ε * R ^ 2) := by gcongr
      _ = _ := by rw [hεd]; field_simp
  rw [abs_sub_comm]
  calc _ ≤ _ := abs_sub_le _ (c⁻¹ * (fieldLap Q (a j) * ‖z‖ ^ 2)) _
    _ < η := by linarith

/-- N39 (958-970). -/
theorem VN_tendsto (hU : IsC2On Q U) (hp : p ∈ U) (hc : 0 < fieldLap Q p)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) :
    TendstoLocallyUniformly (fun N ↦ VN Q N (a N) (scale (fieldLap Q p) N) (θ N))
      (fun z ↦ ‖z‖ ^ 2) atTop :=
  VN_tendsto_along hU hp hc tendsto_id ha θ

end AKMW.Limit

end
