module

public import AKMW.Lib.Limit.Decomp
public import AKMW.Lib.Limit.WeakLap

/-!
# Sequences of rescaled problems: densities and tails (985-1011)

`SeqData` is the setting of Lemma L3 along particle numbers `n j → ∞`, on a small neighborhood `U`
of `p` with the properties `Near` given by Lemma L2.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

/-- The setting of Lemma L3 near `p`, along `n j → ∞`; `c = ΔQ(p)`. -/
structure SeqData (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (p : ℂ) (c : ℝ) (U : Set ℂ)
    (n : ℕ → ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ) (S : Set ℝ) : Prop where
  near : Near Q σ D c U
  hc : fieldLap Q p = c
  mem : p ∈ U
  n_tendsto : Tendsto n atTop atTop
  a_tendsto : Tendsto a atTop (𝓝 p)
  strip : IsStripInterval S
  area : ConvergesInArea (fun j ↦ rescaledSet D (a j) (scale c (n j)) (θ j)) (AKMW.strip S)

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ}

theorem SeqData.eventually_mem (H : SeqData Q σ D p c U n a θ S) (R : ℝ) :
    ∀ᶠ j in atTop, 0 < n j ∧ ∀ z, ‖z‖ ≤ R → chart (a j) (scale c (n j)) (θ j) z ∈ U :=
  (H.n_tendsto.eventually (eventually_gt_atTop 0)).and
    (eventually_chart_mem H.near.c_pos H.n_tendsto H.a_tendsto θ
      (H.near.c2.1.mem_nhds H.mem) R)

/-- The density of `Δ₀ Ψ / 2`. -/
@[expose] noncomputable def limDens (S : Set ℝ) : ℂ → ℝ := (AKMW.strip S).indicator fun _ ↦ 2

theorem limDens_nonneg (S : Set ℝ) (z : ℂ) : 0 ≤ limDens S z :=
  indicator_nonneg (fun _ _ ↦ by norm_num) z

theorem limDens_le (S : Set ℝ) (z : ℂ) : limDens S z ≤ 2 :=
  indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) z

theorem measurableSet_strip (hS : IsStripInterval S) : MeasurableSet (AKMW.strip S) :=
  measurable_re hS.closed.measurableSet

theorem measurable_limDens (hS : IsStripInterval S) : Measurable (limDens S) :=
  measurable_const.indicator (measurableSet_strip hS)

/-- The limit of the rescaled measures. -/
@[expose] noncomputable def limMeas (S : Set ℝ) : Measure ℂ :=
  AKMW.area.withDensity fun z ↦ ENNReal.ofReal (limDens S z)

theorem limMeas_density (hS : IsStripInterval S) (R : ℝ) :
    HasDensityOn (limMeas S) (limDens S) 4 R where
  meas := measurable_limDens hS
  nonneg w _ := limDens_nonneg S w
  le w _ := (limDens_le S w).trans (by norm_num)
  eq := by rw [limMeas, restrict_withDensity measurableSet_ball]

theorem tendsto_tail_limMeas (S : Set ℝ) : Tendsto (tail (limMeas S)) atTop (𝓝 0) := by
  have h : Tendsto (fun R ↦ ENNReal.ofReal 2 * tail AKMW.area R) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul tendsto_tail_area
      (Or.inr (ENNReal.ofReal_ne_top (r := 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) fun R ↦ ?_
  have hle : limMeas S ≤ ENNReal.ofReal 2 • AKMW.area := by
    rw [limMeas, ← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun z ↦ ENNReal.ofReal_le_ofReal (limDens_le S z))
  calc tail (limMeas S) R ≤ ∫⁻ w in (ball 0 R)ᶜ, ENNReal.ofReal ((‖w‖ ^ 3)⁻¹)
        ∂(ENNReal.ofReal 2 • AKMW.area) := lintegral_mono' (Measure.restrict_mono le_rfl hle) le_rfl
    _ = _ := by rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, tail]

/-- The densities converge in `L¹` on discs (985-987). -/
theorem SeqData.tendsto_density (H : SeqData Q σ D p c U n a θ S) (R : ℝ) :
    Tendsto (fun j ↦ ∫⁻ w in ball 0 R,
      ‖lapPsiN Q D c (n j) (a j) (θ j) w / 2 - limDens S w‖ₑ ∂AKMW.area) atTop (𝓝 0) := by
  have hc := H.near.c_pos
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  wlog hεt : ε ≠ ⊤ generalizing ε
  · push Not at hεt; rw [hεt]; exact Eventually.of_forall fun _ ↦ le_top
  set A := AKMW.area (ball (0 : ℂ) R) with hA
  have hAt : A ≠ ⊤ := measure_ball_lt_top.ne
  set δ' : ℝ≥0∞ := ε / 2 / (A + 1) with hδ'
  have hδ0 : 0 < δ' := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by simp [hAt])
  have hδt : δ' ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hεt (by simp)) (by simp)
  set δ := δ'.toReal with hδ
  have hδp : 0 < δ := ENNReal.toReal_pos hδ0.ne' hδt
  have hL : ContinuousAt (fieldLap Q) p :=
    (continuousOn_fieldLap H.near.c2).continuousAt (H.near.c2.1.mem_nhds H.mem)
  have hV : {Z | |fieldLap Q Z - c| < δ * c / 2} ∈ 𝓝 p := by
    have := Metric.tendsto_nhds.1 hL (δ * c / 2) (by positivity)
    rw [H.hc] at this
    exact this
  have ha : ∀ᶠ j in atTop, AKMW.area ((rescaledSet D (a j) (scale c (n j)) (θ j) ∆ AKMW.strip S) ∩
      ball 0 R) ≤ ε / 2 / ENNReal.ofReal 4 :=
    (H.area R).eventually_le_const (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by simp))
  filter_upwards [ha, H.eventually_mem R, eventually_chart_mem hc H.n_tendsto H.a_tendsto θ hV R]
    with j h1 h2 h3
  set E := rescaledSet D (a j) (scale c (n j)) (θ j) with hE
  have hEm : MeasurableSet E := (continuous_chart _ _ _).measurable H.near.measD
  have hTm : MeasurableSet (E ∆ AKMW.strip S) := hEm.symmDiff (measurableSet_strip H.strip)
  have hpt : ∀ w ∈ ball (0 : ℂ) R, ‖lapPsiN Q D c (n j) (a j) (θ j) w / 2 - limDens S w‖ₑ ≤
      δ' + (E ∆ AKMW.strip S).indicator (fun _ ↦ ENNReal.ofReal 4) w := by
    intro w hw
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
    have hU := h2.2 w hwR
    by_cases hT : w ∈ E ∆ AKMW.strip S
    · rw [indicator_of_mem hT, ← ofReal_norm]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      have b1 := lapPsiN_nonneg H.near hU
      have b2 := lapPsiN_le H.near hU
      have b3 := limDens_nonneg S w
      have b4 := limDens_le S w
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [indicator_of_notMem hT, add_zero, ← ofReal_norm]
      rw [← ENNReal.ofReal_toReal hδt]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hwE : w ∈ E
      · have hwS : w ∈ AKMW.strip S := by
          by_contra hcon; exact hT (Or.inl ⟨hwE, hcon⟩)
        rw [lapPsiN, ← hE, indicator_of_mem hwE, limDens, indicator_of_mem hwS]
        have h4 : |fieldLap Q (chart (a j) (scale c (n j)) (θ j) w) - c| < δ * c / 2 := h3 w hwR
        have e : 4 / c * fieldLap Q (chart (a j) (scale c (n j)) (θ j) w) / 2 - 2 =
            2 / c * (fieldLap Q (chart (a j) (scale c (n j)) (θ j) w) - c) := by field_simp; ring
        rw [e, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        calc _ ≤ 2 / c * (δ * c / 2) := by gcongr
          _ = δ := by field_simp
      · have hwS : w ∉ AKMW.strip S := fun hcon ↦ hT (Or.inr ⟨hcon, hwE⟩)
        rw [lapPsiN, ← hE, indicator_of_notMem hwE, limDens, indicator_of_notMem hwS]
        simpa using hδp.le
  calc _ ≤ ∫⁻ w in ball 0 R, (δ' + (E ∆ AKMW.strip S).indicator (fun _ ↦ ENNReal.ofReal 4) w)
        ∂AKMW.area := setLIntegral_mono' measurableSet_ball hpt
    _ = δ' * A + ENNReal.ofReal 4 * AKMW.area ((E ∆ AKMW.strip S) ∩ ball 0 R) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_indicator hTm,
          Measure.restrict_restrict hTm, setLIntegral_const]
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · calc δ' * A ≤ δ' * (A + 1) := by gcongr; exact le_self_add
            _ ≤ ε / 2 := by rw [mul_comm]; exact ENNReal.mul_div_le
        · calc _ ≤ ENNReal.ofReal 4 * (ε / 2 / ENNReal.ofReal 4) := by gcongr
            _ ≤ ε / 2 := ENNReal.mul_div_le
    _ = ε := ENNReal.add_halves ε

/-- The tails are small for large `R`: for each `R ≥ R₀` the bound holds for all large `j`
(1006-1011). -/
theorem SeqData.tail_small (H : SeqData Q σ D p c U n a θ S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R₀, ∀ R ≥ R₀, ∀ᶠ j in atTop,
      tail (resc σ (n j) (a j) (scale c (n j)) (θ j)) R ≤ ε := by
  have hc := H.near.c_pos
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 H.near.c2.1 p H.mem
  have h1 : Tendsto (fun R ↦ ENNReal.ofReal 4 * tail AKMW.area R) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul tendsto_tail_area
      (Or.inr (ENNReal.ofReal_ne_top (r := 4)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (h1.eventually_le_const (ENNReal.half_pos hε.ne'))
  have h2 : Tendsto (fun j ↦ ENNReal.ofReal (2 * scale c (n j) / (c * (η / 2) ^ 3))) atTop
      (𝓝 0) := by
    have := (((tendsto_scale hc).comp H.n_tendsto).const_mul 2).div_const (c * (η / 2) ^ 3)
    simpa using ENNReal.tendsto_ofReal this
  refine ⟨R₀, fun R hR ↦ ?_⟩
  filter_upwards [h2.eventually_le_const (ENNReal.half_pos hε.ne'),
    Metric.tendsto_nhds.1 H.a_tendsto (η / 2) (by positivity),
    H.n_tendsto.eventually (eventually_gt_atTop 0)] with j e1 e2 e3
  have hU : ball (a j) (η / 2) ⊆ U := fun Z hZ ↦ hηU (by
    have := dist_triangle Z (a j) p
    rw [mem_ball] at hZ ⊢; linarith)
  calc _ ≤ _ := tail_resc_le H.near e3 (by positivity) hU R
    _ ≤ ε / 2 + ε / 2 := add_le_add (hR₀ R hR) e1
    _ = ε := ENNReal.add_halves ε

/-- The subtracted potentials converge uniformly on discs. -/
theorem SeqData.subPot_tendsto (H : SeqData Q σ D p c U n a θ S) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ r →
      |subPot (resc σ (n j) (a j) (scale c (n j)) (θ j)) z - subPot (limMeas S) z| ≤ ε := by
  have hμ : ∀ R, ∀ᶠ j in atTop, HasDensityOn (resc σ (n j) (a j) (scale c (n j)) (θ j))
      (fun z ↦ lapPsiN Q D c (n j) (a j) (θ j) z / 2) 4 R := fun R ↦ by
    filter_upwards [H.eventually_mem R] with j hj
    exact resc_density H.near hj.1 fun z hz ↦ hj.2 z (mem_ball_zero_iff.1 hz).le
  have h := Limit.subPot_tendsto hμ (limMeas_density H.strip) (fun ε hε ↦ H.tail_small hε)
    (tendsto_tail_limMeas S) H.tendsto_density r (ENNReal.ofReal_pos.2 hε)
  filter_upwards [h] with j hj z hz
  have := (hj z hz).2
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at this

end AKMW.Limit

end
