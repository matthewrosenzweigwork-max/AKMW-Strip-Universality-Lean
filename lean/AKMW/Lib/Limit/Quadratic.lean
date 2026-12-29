module

public import AKMW.Lib.Limit.Kernel

/-!
# Harmonic polynomials of degree at most two (1016-1026)

The coefficients are controlled by the values on a subset of a disc of almost full measure;
a sequence of such polynomials which converges uniformly on sets of almost full measure in a disc
has convergent coefficients. This replaces the norm comparison in the source.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

/-- `α + Re (β z + γ z²)`. -/
@[expose] noncomputable def hq (c : ℝ × ℂ × ℂ) (z : ℂ) : ℝ := c.1 + (c.2.1 * z + c.2.2 * z ^ 2).re

theorem hq_sub (c d : ℝ × ℂ × ℂ) (z : ℂ) : hq (c - d) z = hq c z - hq d z := by
  simp only [hq, Prod.fst_sub, Prod.snd_sub, sub_mul, add_re, sub_re]; ring

theorem abs_hq_le (c : ℝ × ℂ × ℂ) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    |hq c z| ≤ (1 + r + r ^ 2) * ‖c‖ := by
  have h1 : |c.1| ≤ ‖c‖ := norm_fst_le c
  have h2 : ‖c.2.1‖ ≤ ‖c‖ := (norm_fst_le c.2).trans (norm_snd_le c)
  have h3 : ‖c.2.2‖ ≤ ‖c‖ := (norm_snd_le c.2).trans (norm_snd_le c)
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have h4 : |(c.2.1 * z + c.2.2 * z ^ 2).re| ≤ ‖c‖ * r + ‖c‖ * r ^ 2 := by
    refine (abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, norm_pow]; gcongr
  calc |hq c z| ≤ |c.1| + |(c.2.1 * z + c.2.2 * z ^ 2).re| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A point of a disc all of whose translates by a finite set avoid a small set. -/
theorem exists_translates (V : Finset ℂ) {z₀ : ℂ} {r : ℝ} {F : Set ℂ}
    (h : V.card * area F < area (ball z₀ r)) : ∃ z ∈ ball z₀ r, ∀ v ∈ V, z + v ∉ F := by
  by_contra! hcon
  refine h.not_ge ?_
  calc area (ball z₀ r) ≤ area (⋃ v ∈ V, (fun z ↦ z + v) ⁻¹' F) := by
        refine measure_mono fun z hz ↦ ?_
        obtain ⟨v, hv, hvF⟩ := hcon z hz
        exact mem_biUnion hv hvF
    _ ≤ ∑ v ∈ V, area ((fun z ↦ z + v) ⁻¹' F) := measure_biUnion_finset_le _ _
    _ = V.card * area F := by simp [measure_preimage_add_right]

/-- Recovery of the coefficients from seven values. -/
theorem norm_le_of_values (c : ℝ × ℂ × ℂ) {z : ℂ} {r M ε : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ M)
    (h0 : |hq c z| ≤ ε) (h1 : |hq c (z + r)| ≤ ε) (h2 : |hq c (z + -r)| ≤ ε)
    (h3 : |hq c (z + r * I)| ≤ ε) (h4 : |hq c (z + -(r * I))| ≤ ε)
    (h5 : |hq c (z + r * ((1 + I) / 2))| ≤ ε) (h6 : |hq c (z + -(r * ((1 + I) / 2)))| ≤ ε) :
    ‖c‖ ≤ (1 + (2 / r + 12 / r ^ 2 * M) * (1 + M) + 6 / r ^ 2 * (1 + M ^ 2)) * ε := by
  obtain ⟨α, β, γ⟩ := c
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  have hε : 0 ≤ ε := (abs_nonneg _).trans h0
  set δ := β + 2 * γ * z with hδ
  have key : ∀ v : ℂ, hq (α, β, γ) (z + v) = hq (α, β, γ) z + (δ * v + γ * v ^ 2).re := fun v ↦ by
    have : β * (z + v) + γ * (z + v) ^ 2 = (β * z + γ * z ^ 2) + (δ * v + γ * v ^ 2) := by
      rw [hδ]; ring
    simp only [hq, this, add_re]; ring
  set A := hq (α, β, γ) z with hA
  have e1 : hq (α, β, γ) (z + r) = A + r * δ.re + r ^ 2 * γ.re := by
    rw [key]; simp [pow_two]; ring
  have e2 : hq (α, β, γ) (z + -r) = A - r * δ.re + r ^ 2 * γ.re := by
    rw [key]; simp [pow_two]; ring
  have e3 : hq (α, β, γ) (z + r * I) = A - r * δ.im - r ^ 2 * γ.re := by
    rw [key]; simp [pow_two]; ring
  have e4 : hq (α, β, γ) (z + -(r * I)) = A + r * δ.im - r ^ 2 * γ.re := by
    rw [key]; simp [pow_two]; ring
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = r ^ 2 / 2 := ⟨_, rfl⟩
  have hsq : ((r : ℂ) * ((1 + I) / 2)) ^ 2 = (T : ℂ) * I := by
    rw [hT]; push_cast; linear_combination ((r : ℂ) ^ 2 / 4) * I_sq
  have e5 : hq (α, β, γ) (z + r * ((1 + I) / 2)) + hq (α, β, γ) (z + -(r * ((1 + I) / 2))) =
      2 * A - r ^ 2 * γ.im := by
    rw [key, key, neg_sq, hsq, show r ^ 2 = 2 * T by rw [hT]; ring]; simp; ring
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  rw [abs_le] at h0 h1 h2 h3 h4 h5 h6
  have g1 : |γ.re| ≤ 2 * ε / r ^ 2 := by
    rw [abs_le, ← neg_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  have g2 : |γ.im| ≤ 4 * ε / r ^ 2 := by
    rw [abs_le, ← neg_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [h0.1, h0.2, h5.1, h5.2, h6.1, h6.2]
  have g3 : |δ.re| ≤ ε / r := by
    rw [abs_le, ← neg_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have g4 : |δ.im| ≤ ε / r := by
    rw [abs_le, ← neg_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have n1 : ‖γ‖ ≤ 6 / r ^ 2 * ε := by
    refine (norm_le_abs_re_add_abs_im γ).trans ((add_le_add g1 g2).trans (le_of_eq ?_)); ring
  have n2 : ‖δ‖ ≤ 2 / r * ε := by
    refine (norm_le_abs_re_add_abs_im δ).trans ((add_le_add g3 g4).trans (le_of_eq ?_)); ring
  have n3 : ‖β‖ ≤ (2 / r + 12 / r ^ 2 * M) * ε := by
    have : β = δ - 2 * γ * z := by rw [hδ]; ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have : 2 * ‖γ‖ * ‖z‖ ≤ 2 * (6 / r ^ 2 * ε) * M := by gcongr
    exact (add_le_add n2 this).trans (le_of_eq (by ring))
  have n4 : |α| ≤ ε + (2 / r + 12 / r ^ 2 * M) * ε * M + 6 / r ^ 2 * ε * M ^ 2 := by
    have : α = A - (β * z + γ * z ^ 2).re := by rw [hA, hq]; ring
    rw [this]
    have a1 : |(β * z + γ * z ^ 2).re| ≤ (2 / r + 12 / r ^ 2 * M) * ε * M +
        6 / r ^ 2 * ε * M ^ 2 := by
      refine (abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, norm_pow]; gcongr
    have a2 := abs_sub A (β * z + γ * z ^ 2).re
    have a3 := abs_le.2 h0
    linarith
  have p1 : 0 ≤ (2 / r + 12 / r ^ 2 * M) * ε := by positivity
  have p2 : 0 ≤ (2 / r + 12 / r ^ 2 * M) * ε * M := by positivity
  have p3 : 0 ≤ 6 / r ^ 2 * ε := by positivity
  have p4 : 0 ≤ 6 / r ^ 2 * ε * M ^ 2 := by positivity
  have e : (1 + (2 / r + 12 / r ^ 2 * M) * (1 + M) + 6 / r ^ 2 * (1 + M ^ 2)) * ε =
      ε + (2 / r + 12 / r ^ 2 * M) * ε + (2 / r + 12 / r ^ 2 * M) * ε * M + 6 / r ^ 2 * ε +
        6 / r ^ 2 * ε * M ^ 2 := by ring
  rw [e]
  refine max_le ?_ (max_le ?_ ?_)
  · change |α| ≤ _; linarith
  · change ‖β‖ ≤ _; linarith
  · change ‖γ‖ ≤ _; linarith

/-- The coefficients are bounded by the values on a set of almost full measure in a disc. -/
theorem exists_norm_le_of_large (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (c : ℝ × ℂ × ℂ) (ε : ℝ),
      area (ball z₀ ρ \ {z | |hq c z| ≤ ε}) ≤ δ → ‖c‖ ≤ K * ε := by
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  set M := ‖z₀‖ + r with hM
  have hpos : 0 < area (ball z₀ r) := area_pos_of_isOpen isOpen_ball ⟨z₀, mem_ball_self hr0⟩
  have hfin : area (ball z₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨1 + (2 / r + 12 / r ^ 2 * M) * (1 + M) + 6 / r ^ 2 * (1 + M ^ 2), by positivity,
    area (ball z₀ r) / 8, ENNReal.div_pos hpos.ne' (by simp), fun c ε h ↦ ?_⟩
  classical
  let V : Finset ℂ := {0, (r : ℂ), -(r : ℂ), (r : ℂ) * I, -((r : ℂ) * I),
    (r : ℂ) * ((1 + I) / 2), -((r : ℂ) * ((1 + I) / 2))}
  have hcard : V.card ≤ 7 := 
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
  have hV : ∀ v ∈ V, ‖v‖ ≤ r := by
    have a1 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have a2 : ‖(r : ℂ) * I‖ = r := by rw [norm_mul, a1, Complex.norm_I, mul_one]
    have a3 : ‖(r : ℂ) * ((1 + I) / 2)‖ ≤ r := by
      rw [norm_mul, a1, norm_div, Complex.norm_ofNat]
      have : ‖(1 : ℂ) + I‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_I]; norm_num)
      calc _ ≤ r * (2 / 2) := by gcongr
        _ = r := by ring
    intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hr0.le
    · exact a1.le
    · rw [norm_neg]; exact a1.le
    · exact a2.le
    · rw [norm_neg]; exact a2.le
    · exact a3
    · rw [norm_neg]; exact a3
  obtain ⟨z, hz, hzV⟩ := exists_translates V (z₀ := z₀) (r := r)
    (F := ball z₀ ρ \ {z | |hq c z| ≤ ε}) (by
      calc (V.card : ℝ≥0∞) * _ ≤ 7 * (area (ball z₀ r) / 8) := by
            gcongr; exact_mod_cast hcard
        _ < 8 * (area (ball z₀ r) / 8) := by
            refine (ENNReal.mul_lt_mul_iff_left ?_ ?_).2 (by norm_num)
            · exact (ENNReal.div_pos hpos.ne' (by simp)).ne'
            · exact ENNReal.div_ne_top hfin (by simp)
        _ = _ := ENNReal.mul_div_cancel (by simp) (by simp))
  have hval : ∀ v ∈ V, |hq c (z + v)| ≤ ε := fun v hv ↦ by
    by_contra hcon
    refine hzV v hv ⟨?_, hcon⟩
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_add_le (z - z₀) v
    have h2 := hV v hv
    rw [show z + v - z₀ = z - z₀ + v by ring]
    linarith
  have hzM : ‖z‖ ≤ M := by
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub z₀ z
    rw [norm_sub_rev] at this
    linarith
  refine norm_le_of_values c hr0 hzM ?_ (hval _ (by simp [V])) (hval _ (by simp [V]))
    (hval _ (by simp [V])) (hval _ (by simp [V])) (hval _ (by simp [V])) (hval _ (by simp [V]))
  simpa using hval 0 (by simp [V])

/-- Convergence of the coefficients. -/
theorem hq_tendsto {P : ℕ → ℝ × ℂ × ℂ} {E : ℕ → Set ℂ} {F : ℂ → ℝ} (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hE : Tendsto (fun j ↦ area (ball z₀ ρ \ E j)) atTop (𝓝 0))
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ᵐ z ∂area, z ∈ ball z₀ ρ → z ∈ E j → |hq (P j) z - F z| ≤ ε) :
    ∃ P' : ℝ × ℂ × ℂ, Tendsto P atTop (𝓝 P') := by
  obtain ⟨K, hK, δ, hδ, H⟩ := exists_norm_le_of_large z₀ hρ
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  set η := ε / (4 * K) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((h η hη0).and (hE.eventually_le_const (ENNReal.half_pos hδ.ne')))
  have hbad : ∀ j ≥ J, area (ball z₀ ρ \ {z | |hq (P j) z - F z| ≤ η}) ≤ δ / 2 := by
    intro j hj
    refine le_trans (measure_mono_ae ?_) (hJ j hj).2
    filter_upwards [(hJ j hj).1] with z hz hz'
    exact ⟨hz'.1, fun hzE ↦ hz'.2 (hz hz'.1 hzE)⟩
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1 := H (P j - P J) (2 * η) (by
    calc _ ≤ area ((ball z₀ ρ \ {z | |hq (P j) z - F z| ≤ η}) ∪
          (ball z₀ ρ \ {z | |hq (P J) z - F z| ≤ η})) := by
          refine measure_mono fun z hz ↦ ?_
          by_contra hcon
          have a1 : |hq (P j) z - F z| ≤ η := by
            by_contra h'; exact hcon (Or.inl ⟨hz.1, h'⟩)
          have a2 : |hq (P J) z - F z| ≤ η := by
            by_contra h'; exact hcon (Or.inr ⟨hz.1, h'⟩)
          refine hz.2 ?_
          rw [mem_ofPred_eq, hq_sub]
          have := abs_sub_le (hq (P j) z) (F z) (hq (P J) z)
          rw [abs_sub_comm (F z)] at this
          linarith
      _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add (hbad j hj) (hbad J le_rfl))
      _ = δ := ENNReal.add_halves δ)
  rw [dist_eq_norm]
  calc _ ≤ K * (2 * η) := h1
    _ = ε / 2 := by rw [hη]; field_simp; norm_num
    _ < ε := by linarith

end AKMW.Limit

end
