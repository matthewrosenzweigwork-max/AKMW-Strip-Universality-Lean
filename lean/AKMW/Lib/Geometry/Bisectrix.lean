module

public import AKMW.Lib.Geometry.Center
public import AKMW.Lib.Geometry.DepthPrinted
public import AKMW.Lib.Geometry.Nearest

/-!
# Comparison with the bisectrix (698-718)
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate ContDiff

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ y₁ C r : ℝ}

theorem arcs_continuousOn (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hy₁ : y₁ < y₀) {f : ℝ → ℝ} (hf : f ∈ ({fm, fp} : Set (ℝ → ℝ))) :
    ContinuousOn f (Icc 0 y₁) := by
  have hA := isArcPair_of hB
  have hs : Icc 0 y₁ ⊆ Ico 0 y₀ := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hy₁⟩
  rcases hf with rfl | rfl
  · exact hA.smooth_left.continuousOn.mono hs
  · exact hA.smooth_right.continuousOn.mono hs

/-- (709-713) For centers `x_δ + i y_δ` at the closest points and `|y - y_δ| ≤ 2 δ`, the second
derivative of the squared distance to the points of each graph is `2 + o(1)`. -/
theorem second_deriv_tendsto (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hy₁ : y₁ ∈ Ioo 0 y₀)
    (hreg : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {x y : ℕ → ℝ} (ha : ∀ᶠ n in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (δ n) (p + τ * (x n + y n * I))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ t, |t - y n| ≤ 2 * δ n →
      deriv (deriv fun t ↦ (f t - x n) ^ 2 + (t - y n) ^ 2) t =
        2 + 2 * deriv f t ^ 2 + 2 * (f t - x n) * deriv (deriv f) t ∧
      |deriv (deriv fun t ↦ (f t - x n) ^ 2 + (t - y n) ^ 2) t - 2| ≤ ε := by
  obtain ⟨hτ, -, r₀, -, h⟩ := exists_localBranch hD hB
  obtain ⟨w, hwa, hw0, hs⟩ := exists_seq hD hB hr hδ hδ0 ha
  have hw : ∀ n, w n = x n + y n * I := fun n ↦ ((frame p τ hτ).injective (hwa n)).symm
  have hre : ∀ n, (w n).re = x n := fun n ↦ by rw [hw]; simp
  have him : ∀ n, (w n).im = y n := fun n ↦ by rw [hw]; simp
  set κ := min 1 (ε / 4) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨η₁, hη₁, e1⟩ := h.flat_left.abs_deriv_le hκ0
  obtain ⟨η₂, hη₂, e2⟩ := h.flat_right.abs_deriv_le hκ0
  have hlim : Tendsto (fun n ↦ 2 * (w n).im) atTop (𝓝 0) := by
    simpa using ((continuous_im.tendsto' 0 0 rfl).comp hw0).const_mul 2
  set ε' := min (1 / 16) (ε / (80 * (|C| + 1))) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [hs ε' hε'0 ((min_le_left _ _).trans (by norm_num)) y₁ hy₁.1, hδ,
    hlim.eventually (gt_mem_nhds (lt_min hη₁ hη₂))] with n ⟨g, _, g2, g3, g4, _⟩ hδn g5
  intro f hf t ht
  have hi := g.im_pos
  rw [← him] at ht
  have k1 : 8 * δ n ≤ (w n).im := by
    have : 2 * ε' * (w n).im ≤ 2 * (1 / 16) * (w n).im := by gcongr; exact min_le_left _ _
    linarith
  have ht' := abs_le.1 ht
  have htI : t ∈ Ioo 0 y₁ := ⟨by linarith [ht'.1], by linarith [ht'.2, g.height_le]⟩
  have hx : |(w n).re - f (w n).im| ≤ 2 * δ n := by
    have h1 : ε' * δ n ≤ 1 * δ n := by
      gcongr; exact (min_le_left _ _).trans (by norm_num)
    rw [abs_le] at g3 g4 ⊢
    rcases hf with rfl | rfl <;> constructor <;> linarith [g3.1, g3.2, g4.1, g4.2]
  have k2 := second_term_le (hreg f hf).2 hδn k1 g.height_le (fun y hy ↦
    (g.lip f hf y hy).trans (mul_le_of_le_one_left (abs_nonneg _)
      ((min_le_left _ _).trans (by norm_num)))) hx (z := w n) (by simpa using hδn.le)
    (t := t) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have k3 : 10 * C * δ n / (w n).im ≤ ε / 4 := by
    rw [div_le_iff₀ hi]
    have h1 : 2 * ε' * (w n).im ≤ 2 * (ε / (80 * (|C| + 1))) * (w n).im := by
      gcongr; exact min_le_right _ _
    calc 10 * C * δ n ≤ 10 * (|C| + 1) * (2 * (ε / (80 * (|C| + 1))) * (w n).im) := by
          gcongr
          · linarith [le_abs_self C]
          · exact g2.trans h1
      _ = ε / 4 * (w n).im := by field_simp; ring
  have k4 : |deriv f t| ≤ κ := by
    have h1 : t < min η₁ η₂ := by linarith [ht'.2]
    rcases hf with rfl | rfl
    · exact e1 t ⟨htI.1, h1.trans_le (min_le_left _ _)⟩
    · exact e2 t ⟨htI.1, h1.trans_le (min_le_right _ _)⟩
  have k5 : deriv f t ^ 2 ≤ ε / 4 := by
    rw [← sq_abs]
    have h1 : κ ≤ 1 := min_le_left _ _
    have h2 : κ ≤ ε / 4 := min_le_right _ _
    nlinarith [abs_nonneg (deriv f t)]
  have k6 := second_deriv_sq_dist (x n) (y n) ((hreg f hf).1 t htI)
  refine ⟨k6, ?_⟩
  rw [k6]
  rw [hre] at k2
  have k7 := abs_le.1 (k2.trans k3)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (deriv f t), k7.1, k7.2]

/-- The distance to an arc, in coordinates: change of frame for the derivative. -/
theorem infDist_arcSet (hτ : ‖τ‖ = 1) (f : ℝ → ℝ) (w : ℂ) :
    infDist (p + τ * w) (arcSet p τ f y₁) = infDist w (arc f y₁) := by
  rw [infDist_frame hτ, frame_preimage_arcSet hτ]; rfl

theorem infDist_arcSet_eq (hτ : ‖τ‖ = 1) (f : ℝ → ℝ) :
    (fun z ↦ infDist z (arcSet p τ f y₁)) =
      (fun w ↦ infDist w (arc f y₁)) ∘ fun z ↦ conj τ * (z - p) := by
  funext z
  obtain ⟨w, rfl⟩ := exists_frame (p := p) hτ z
  have h1 : conj τ * (p + τ * w - p) = w := (frame p τ hτ).symm_apply_apply w
  simp only [Function.comp, h1]
  exact infDist_arcSet hτ f w

/-- (713-716) In coordinates, eventually: nearest points on each arc are unique and smooth in the
center, the distance is smooth, and its gradient is close to `(1, 0)` for the left and to `(-1, 0)`
for the right arc. -/
theorem nearest_eventually (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hy₁ : y₁ ∈ Ioo 0 y₀)
    (hreg : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n))
    {w : ℕ → ℂ} (hw : ∀ n, a n = p + τ * w n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∃ T : ℂ → ℝ, ContDiffAt ℝ ω T (w n) ∧
      ContDiffAt ℝ ω (fun z ↦ (f (T z) + T z * I : ℂ)) (w n) ∧
      ContDiffAt ℝ ω (fun z ↦ infDist z (arc f y₁)) (w n) ∧
      ∀ᶠ z in 𝓝 (w n), T z ∈ Ioo 0 y₁ ∧
        ∀ t ∈ Icc 0 y₁, t ≠ T z → dist z (f (T z) + T z * I) < dist z (f t + t * I)) ∧
      |fderiv ℝ (fun z ↦ infDist z (arc fm y₁)) (w n) 1 - 1| ≤ ε ∧
      |fderiv ℝ (fun z ↦ infDist z (arc fp y₁)) (w n) 1 + 1| ≤ ε ∧
      |fderiv ℝ (fun z ↦ infDist z (arc fm y₁)) (w n) I| ≤ ε ∧
      |fderiv ℝ (fun z ↦ infDist z (arc fp y₁)) (w n) I| ≤ ε := by
  obtain ⟨hτ, -⟩ := exists_localBranch hD hB
  obtain ⟨w', hwa, hw0, hs⟩ := exists_seq hD hB hr hδ hδ0 ha
  obtain rfl : w' = w := funext fun n ↦ (frame p τ hτ).injective ((hwa n).symm.trans (hw n))
  set ε' := min (min (1 / 16) (1 / (40 * (|C| + 1)))) (min (ε / 2) (ε ^ 2 / 4)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have l1 : ε' ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε' ≤ 1 / (40 * (|C| + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε' ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε' ≤ ε ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hs ε' hε'0 (l1.trans (by norm_num)) y₁ hy₁.1, hδ]
    with n ⟨g, _, g2, g3, g4, g5⟩ hδn
  have hi := g.im_pos
  have k1 : 8 * δ n ≤ (w' n).im := by
    have : 2 * ε' * (w' n).im ≤ 2 * (1 / 16) * (w' n).im := by gcongr
    linarith
  have k3 : 20 * C * δ n ≤ (w' n).im := by
    have h1 : 2 * ε' * (w' n).im ≤ 2 * (1 / (40 * (|C| + 1))) * (w' n).im := by gcongr
    calc 20 * C * δ n ≤ 20 * (|C| + 1) * (2 * (1 / (40 * (|C| + 1))) * (w' n).im) := by
          gcongr
          · linarith [le_abs_self C]
          · exact g2.trans h1
      _ = (w' n).im := by field_simp; norm_num
  have hεδ : ε' * δ n ≤ 1 / 16 * δ n := by gcongr
  have hx : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), |(w' n).re - f (w' n).im| ≤ 2 * δ n := by
    intro f hf
    rw [abs_le] at g3 g4 ⊢
    rcases hf with rfl | rfl <;> constructor <;> linarith [g3.1, g3.2, g4.1, g4.2]
  -- the gradient, given the side
  have key : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∃ T : ℂ → ℝ, ContDiffAt ℝ ω T (w' n) ∧
      ContDiffAt ℝ ω (fun z ↦ (f (T z) + T z * I : ℂ)) (w' n) ∧
      ContDiffAt ℝ ω (fun z ↦ infDist z (arc f y₁)) (w' n) ∧
      (∀ᶠ z in 𝓝 (w' n), T z ∈ Ioo 0 y₁ ∧
        ∀ t ∈ Icc 0 y₁, t ≠ T z → dist z (f (T z) + T z * I) < dist z (f t + t * I)) ∧
      ∀ s : ℝ, s ^ 2 = 1 → |s * ((w' n).re - f (w' n).im) - δ n| ≤ ε' * δ n →
        |s * fderiv ℝ (fun z ↦ infDist z (arc f y₁)) (w' n) 1 - 1| ≤ ε ∧
        |fderiv ℝ (fun z ↦ infDist z (arc f y₁)) (w' n) I| ≤ ε := by
    intro f hf
    have hlip : ∀ y ∈ Icc 0 (3 * (w' n).im / 2), |f (w' n).im - f y| ≤ |(w' n).im - y| := fun y hy ↦
      (g.lip f hf y hy).trans (mul_le_of_le_one_left (abs_nonneg _) (l1.trans (by norm_num)))
    obtain ⟨T, hT, hTm⟩ := nearest_smooth (arcs_continuousOn hB hy₁.2 hf) (hreg f hf).1
      (hreg f hf).2 hδn k1 k3 g.height_le hlip (hx f hf) (g5 f hf)
    obtain ⟨m1, m2, m3, m4⟩ := infDist_arc_smooth (hreg f hf).1 hδn (g5 f hf) hT hTm
    refine ⟨T, hT, m1, m3, hTm, fun s hs1 hs2 ↦ ?_⟩
    have n1 := m4 1
    have n2 := m4 I
    simp only [one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add] at n1 n2
    set A := fderiv ℝ (fun z ↦ infDist z (arc f y₁)) (w' n) 1
    set B := fderiv ℝ (fun z ↦ infDist z (arc f y₁)) (w' n) I
    have n3 : A ^ 2 + B ^ 2 = 1 := by
      have h1 := Good.dist_arc f (T (w' n)) (w' n)
      rw [m2, ← n1, ← n2] at h1
      have h2 : δ n ^ 2 * (A ^ 2 + B ^ 2) = δ n ^ 2 * 1 := by linarith
      exact mul_left_cancel₀ (pow_pos hδn 2).ne' h2
    have hTd : |(w' n).im - T (w' n)| ≤ δ n := by
      have h1 := abs_im_sub_le (w' n) (f (T (w' n)) + T (w' n) * I)
      rw [m2] at h1; simpa using h1
    have hTI := hTm.self_of_nhds.1
    have hlipT := g.lip f hf (T (w' n)) ⟨hTI.1.le, by linarith [(abs_le.1 hTd).1]⟩
    have hs' : |s| = 1 := by
      rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by rw [hs1]; norm_num) with h | h <;> simp [h]
    have n4 : |s * (f (w' n).im - f (T (w' n)))| ≤ ε' * δ n := by
      rw [abs_mul, hs', one_mul]
      exact hlipT.trans (by gcongr)
    have n5 : |δ n * (s * A - 1)| ≤ δ n * (2 * ε') := by
      have : δ n * (s * A - 1) = (s * ((w' n).re - f (w' n).im) - δ n) +
          s * (f (w' n).im - f (T (w' n))) := by linear_combination s * n1
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hδn] at n5
    have n6 := le_of_mul_le_mul_left n5 hδn
    refine ⟨n6.trans (by linarith), ?_⟩
    have n7 := (abs_le.1 n6).1
    have n8 : (s * A) ^ 2 = A ^ 2 := by rw [mul_pow, hs1, one_mul]
    have n9 : B ^ 2 ≤ ε ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq n9 hε.le
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · obtain ⟨T, h1, h2, h3, h4, -⟩ := key f hf
    exact ⟨T, h1, h2, h3, h4⟩
  · obtain ⟨-, -, -, -, -, h1⟩ := key fm (by simp)
    obtain ⟨-, -, -, -, -, h2⟩ := key fp (by simp)
    obtain ⟨a1, a2⟩ := h1 1 (by norm_num) (by
      rw [abs_le] at g4 ⊢; constructor <;> linarith [g4.1, g4.2])
    obtain ⟨b1, b2⟩ := h2 (-1) (by norm_num) (by
      rw [abs_le] at g3 ⊢; constructor <;> linarith [g3.1, g3.2])
    refine ⟨by simpa using a1, ?_, a2, b2⟩
    rw [abs_le] at b1 ⊢
    constructor <;> linarith [b1.1, b1.2]

/-- (702-704) Seen from the center, the direction of the tip tends to `-iτ`. The rotation by
`π + o(1)` that follows is `rotation_tendsto`. -/
theorem tip_direction (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n)) :
    Tendsto (fun n ↦ (p - a n) / dist p (a n)) atTop (𝓝 (-(I * τ))) := by
  obtain ⟨hτ, -⟩ := exists_localBranch hD hB
  obtain ⟨w, hwa, hw0, hs⟩ := exists_seq hD hB hr hδ hδ0 ha
  have h1 : Tendsto (fun n ↦ w n / ‖w n‖) atTop (𝓝 I) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs (min (ε / 4) (1 / 8)) (by positivity) (min_le_right _ _) 1 one_pos]
      with n ⟨g, _⟩
    have hi := g.im_pos
    have h2 := (le_abs_self _).trans (abs_im_le_norm (w n))
    have h3 : 0 < ‖w n‖ := hi.trans_le h2
    have h4 := norm_le_re_im (w n)
    rw [abs_of_pos hi] at h4
    have h5 : |(w n).re| ≤ ε / 4 * (w n).im := g.re_le.trans (by gcongr; exact min_le_left _ _)
    have h6 : w n / ‖w n‖ - I = (w n - ‖w n‖ * I) / ‖w n‖ := by
      have : (‖w n‖ : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      field_simp
    rw [dist_eq_norm, h6, norm_div, Complex.norm_real, norm_norm, div_lt_iff₀ h3]
    have h7 := norm_le_re_im (w n - ‖w n‖ * I)
    have h8 : (w n - ‖w n‖ * I).re = (w n).re := by simp
    have h9 : (w n - ‖w n‖ * I).im = (w n).im - ‖w n‖ := by simp
    rw [h8, h9, abs_of_nonpos (by linarith : (w n).im - ‖w n‖ ≤ 0)] at h7
    have h10 : ε / 4 * (w n).im ≤ ε / 4 * ‖w n‖ := by gcongr
    nlinarith [mul_pos hε h3]
  have h2 := h1.const_mul (-τ)
  rw [show -τ * I = -(I * τ) by ring] at h2
  refine h2.congr fun n ↦ ?_
  rw [hwa, dist_comm, dist_frame_tip hτ]
  ring

/-- A real linear functional which tends to `(2, 0)` in the frame `(τ, iτ)` has kernel tending to
the direction `iτ` (717-718). -/
theorem kernel_direction (hτ : ‖τ‖ = 1) {L : ℕ → ℂ →L[ℝ] ℝ}
    (h1 : Tendsto (fun n ↦ L n τ) atTop (𝓝 2)) (h2 : Tendsto (fun n ↦ L n (I * τ)) atTop (𝓝 0))
    {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ = 1) (h0 : ∀ᶠ n in atTop, L n (v n) = 0) :
    Tendsto (fun n ↦ v n ^ 2) atTop (𝓝 (-(τ ^ 2))) := by
  choose u hu using fun n ↦ exists_frame (p := 0) hτ (v n)
  have hu' : ∀ n, v n = τ * u n := fun n ↦ by rw [hu, zero_add]
  have hu1 : ∀ n, ‖u n‖ = 1 := fun n ↦ by have := hv n; rwa [hu', norm_mul, hτ, one_mul] at this
  have hL : ∀ n, L n (v n) = (u n).re * L n τ + (u n).im * L n (I * τ) := by
    intro n
    have : v n = (u n).re • τ + (u n).im • (I * τ) := by
      rw [real_smul, real_smul, hu']
      conv_lhs => rw [← re_add_im (u n)]
      ring
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hre : Tendsto (fun n ↦ (u n).re) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n ↦ |L n (I * τ)|) atTop (𝓝 0) := by simpa using h2.abs
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h0, h1.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n a1 a2
    rw [hL] at a1
    have a3 : |(u n).im| ≤ 1 := (abs_im_le_norm _).trans_eq (hu1 n)
    have a4 : |(u n).re| * L n τ = |(u n).im| * |L n (I * τ)| := by
      have h4 := congrArg abs (eq_neg_of_add_eq_zero_left a1)
      rwa [abs_neg, abs_mul, abs_mul, abs_of_pos (one_pos.trans a2)] at h4
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u n).re, abs_nonneg (L n (I * τ))]
  have hsq : Tendsto (fun n ↦ u n ^ 2) atTop (𝓝 (-1)) := by
    have h3 : ∀ n, u n ^ 2 = -1 + 2 * ((u n).re : ℂ) * u n := by
      intro n
      have h4 : (u n).re ^ 2 + (u n).im ^ 2 = 1 := by
        have := normSq_eq_norm_sq (u n)
        rw [hu1, normSq_apply] at this; linarith
      apply Complex.ext
      · simp [sq]; linarith
      · simp [sq]; ring
    have h5 : Tendsto (fun n ↦ 2 * ((u n).re : ℂ) * u n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h6 : Tendsto (fun n ↦ 2 * |(u n).re|) atTop (𝓝 0) := by simpa using hre.abs.const_mul 2
      refine h6.congr fun n ↦ ?_
      rw [norm_mul, norm_mul, hu1, Complex.norm_real, Real.norm_eq_abs]; simp
    simpa [h3] using h5.const_add (-1)
  have := hsq.const_mul (τ ^ 2)
  rw [mul_neg_one] at this
  exact this.congr fun n ↦ by rw [hu', mul_pow]

/-- N24 (698-718). -/
theorem bisectrix_comparison (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hy₁ : y₁ ∈ Ioo 0 y₀) (hreg : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n)) :
    Tendsto (fun n ↦ (p - a n) / dist p (a n)) atTop (𝓝 (-(I * τ))) ∧
    (∀ᶠ n in atTop, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      (∃! b, b ∈ arcSet p τ f y₁ ∧ dist (a n) b = infDist (a n) (arcSet p τ f y₁)) ∧
      ContDiffAt ℝ 1 (fun z ↦ infDist z (arcSet p τ f y₁)) (a n) ∧
      ∃ g : ℂ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) g (a n) ∧ ∀ᶠ z in 𝓝 (a n), g z ∈ arcSet p τ f y₁ ∧
        ∀ b ∈ arcSet p τ f y₁, b ≠ g z → dist z (g z) < dist z b) ∧
    Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) τ) atTop (𝓝 2) ∧
    Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) (I * τ)) atTop (𝓝 0) ∧
    ∀ v : ℕ → ℂ, (∀ n, ‖v n‖ = 1) → (∀ᶠ n in atTop, fderiv ℝ (fun z ↦
      infDist z (arcSet p τ fm y₁) - infDist z (arcSet p τ fp y₁)) (a n) (v n) = 0) →
      Tendsto (fun n ↦ v n ^ 2) atTop (𝓝 (-(τ ^ 2))) := by
  have hδ' : ∀ᶠ n in atTop, 0 < δ n := .of_forall hδ
  obtain ⟨hτ, -⟩ := exists_localBranch hD hB
  choose w hw using fun n ↦ exists_frame (p := p) hτ (a n)
  have hev := fun ε (hε : (0 : ℝ) < ε) ↦ nearest_eventually hD hB hy₁ hreg hr hδ' hδ0 ha hw hε
  set φ : ℂ → ℂ := fun z ↦ conj τ * (z - p) with hφ
  have hφa : ∀ n, φ (a n) = w n := fun n ↦ by
    rw [hw]; exact (frame p τ hτ).symm_apply_apply (w n)
  have hφi : ∀ z, p + τ * φ z = z := fun z ↦ (frame p τ hτ).apply_symm_apply z
  have hφs : ContDiff ℝ ω φ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hφd : ∀ z, HasFDerivAt φ (conj τ • ContinuousLinearMap.id ℝ ℂ) z := fun z ↦
    ((hasFDerivAt_id z).sub_const p).const_mul (conj τ)
  have hττ : conj τ * τ = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hτ]; simp
  have hdiff : ∀ {f : ℝ → ℝ} {n}, ContDiffAt ℝ ω (fun z ↦ infDist z (arc f y₁)) (w n) →
      ContDiffAt ℝ ω (fun z ↦ infDist z (arcSet p τ f y₁)) (a n) ∧
      ∀ u, fderiv ℝ (fun z ↦ infDist z (arcSet p τ f y₁)) (a n) (τ * u) =
        fderiv ℝ (fun z ↦ infDist z (arc f y₁)) (w n) u := by
    intro f n hf
    rw [← hφa n] at hf
    rw [infDist_arcSet_eq hτ f]
    refine ⟨hf.comp (a n) hφs.contDiffAt, fun u ↦ ?_⟩
    rw [((hf.differentiableAt (by simp)).hasFDerivAt.comp (a n) (hφd (a n))).fderiv, hφa]
    have h1 : (conj τ • ContinuousLinearMap.id ℝ ℂ) (τ * u) = u := by
      change conj τ * (τ * u) = u
      rw [← mul_assoc, hττ, one_mul]
    rw [ContinuousLinearMap.comp_apply, h1]
  have hsub : ∀ (A B : ℂ →L[ℝ] ℝ) (u : ℂ), (A - B) u = A u - B u := fun _ _ _ ↦ rfl
  have hgrad : ∀ ε > 0, ∀ᶠ n in atTop,
      |fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
        infDist z (arcSet p τ fp y₁)) (a n) τ - 2| ≤ 2 * ε ∧
      |fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
        infDist z (arcSet p τ fp y₁)) (a n) (I * τ)| ≤ 2 * ε := by
    intro ε hε
    filter_upwards [hev ε hε] with n ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨-, -, -, m1, -⟩ := h1 fm (by simp)
    obtain ⟨-, -, -, m2, -⟩ := h1 fp (by simp)
    obtain ⟨m1, m1'⟩ := hdiff m1
    obtain ⟨m2, m2'⟩ := hdiff m2
    rw [fderiv_fun_sub (m1.differentiableAt (by simp)) (m2.differentiableAt (by simp)),
      hsub, hsub, mul_comm I τ, m1' I, m2' I]
    have e1 := m1' 1
    have e2 := m2' 1
    rw [mul_one] at e1 e2
    rw [e1, e2]
    rw [abs_le] at h2 h3 h4 h5 ⊢
    refine ⟨⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩, abs_le.2
      ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩⟩
  have hlim1 : Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) τ) atTop (𝓝 2) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hgrad (ε / 4) (by positivity)] with n h
    rw [Real.dist_eq]; linarith [h.1]
  have hlim2 : Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) (I * τ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hgrad (ε / 4) (by positivity)] with n h
    rw [Real.dist_eq, sub_zero]; linarith [h.2]
  refine ⟨tip_direction hD hB hr hδ' hδ0 ha, ?_, hlim1, hlim2,
    fun v hv h0 ↦ kernel_direction hτ hlim1 hlim2 hv h0⟩
  filter_upwards [hev 1 one_pos] with n ⟨h1, _⟩ f hf
  obtain ⟨T, hT, hg, hd, hmin⟩ := h1 f hf
  set g : ℂ → ℂ := fun z ↦ p + τ * (f (T (φ z)) + T (φ z) * I) with hgdef
  have hmin' : ∀ᶠ z in 𝓝 (a n), g z ∈ arcSet p τ f y₁ ∧
      ∀ b ∈ arcSet p τ f y₁, b ≠ g z → dist z (g z) < dist z b := by
    have h2 : Tendsto φ (𝓝 (a n)) (𝓝 (w n)) := by
      rw [← hφa n]; exact hφs.continuous.tendsto _
    filter_upwards [h2.eventually hmin] with z ⟨h3, h4⟩
    refine ⟨⟨T (φ z), Ioo_subset_Icc_self h3, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hne
    have h5 := h4 t ht fun h ↦ hne (by simp only [hgdef, h])
    rw [← dist_frame (p := p) hτ, ← dist_frame (p := p) hτ (φ z), hφi] at h5
    exact h5
  refine ⟨?_, (hdiff hd).1.of_le (by simp), g, ?_, hmin'⟩
  · obtain ⟨h2, h3⟩ := hmin'.self_of_nhds
    refine ⟨g (a n), ⟨h2, le_antisymm ((le_infDist ⟨_, h2⟩).2 fun b hb ↦ ?_)
      (infDist_le_dist_of_mem h2)⟩, ?_⟩
    · by_cases h4 : b = g (a n)
      · rw [h4]
      · exact (h3 b hb h4).le
    · rintro b ⟨hb, hb2⟩
      by_contra h4
      exact absurd (h3 b hb h4) (not_lt.2 (by rw [hb2]; exact infDist_le_dist_of_mem h2))
  · have h2 : ContDiffAt ℝ ω (fun z ↦ (f (T (φ z)) + T (φ z) * I : ℂ)) (a n) := by
      rw [← hφa n] at hg
      exact ContDiffAt.comp (a n) (g := fun z ↦ (f (T z) + T z * I : ℂ)) hg hφs.contDiffAt
    exact (contDiffAt_const.add (contDiffAt_const.mul h2)).of_le (by simp)

end AKMW.Geometry

end
