module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import AKMW.Lib.Potential.Asymptotics
public import AKMW.Lib.Potential.Weights
public import AKMW.Lib.Processes.Area

/-!
# The weights are measurable, finite, not almost everywhere zero, and decay

For `λ ≠ 0`, in the unrestricted setting with any confinement strength and for a local droplet with
hard confinement, `w_N(Z) ≤ C (1 + |Z|)^{-(2N+δ)}` for almost every `Z`, for some `δ > 0`
(paper 460-480, 896-902).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Processes

open Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {N : ℕ} {lam : ℝ≥0∞}

/-- The exponential weight at a point where the potential is real. -/
theorem expWeight_coe {V : ℂ → EReal} {z : ℂ} {v : ℝ} (h : V z = v) (N : ℕ) :
    expWeight V N z = ENNReal.ofReal (Real.exp (-(N * v))) := by
  rw [expWeight, h, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe]

/-- The exponential weight vanishes where the potential is `+∞`. -/
theorem expWeight_top {V : ℂ → EReal} {z : ℂ} (h : V z = ⊤) (hN : 1 ≤ N) :
    expWeight V N z = 0 := by
  rw [expWeight, h, ← EReal.coe_coe_eq_natCast, EReal.coe_mul_top_of_pos (by exact_mod_cast hN),
    EReal.neg_top, EReal.exp_bot]

/-- The interpolated potential at a point where `Q` is real. -/
theorem interp_coe {z : ℂ} {r q : ℝ} (hr : hatQ Q σ z = r) (hq : Q z = q) (hlam : lam ≠ ⊤) :
    interp Q σ lam z = ((r + lam.toReal * (q - r) : ℝ) : EReal) := by
  rw [interp, hr, hq, ← EReal.coe_ennreal_toReal hlam, ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_add]

/-- The interpolated potential at a point where `Q = +∞`. -/
theorem interp_top {z : ℂ} {r : ℝ} (hr : hatQ Q σ z = r) (hq : Q z = ⊤) (hlam : lam ≠ ⊤)
    (hlam0 : lam ≠ 0) : interp Q σ lam z = ⊤ := by
  rw [interp, hr, hq, ← EReal.coe_ennreal_toReal hlam, EReal.top_sub_coe,
    EReal.coe_mul_top_of_pos (ENNReal.toReal_pos hlam0 hlam), EReal.coe_add_top]

/-- For finite `λ ≠ 0` the weight is the exponential of a real function where `Q` is finite, and
zero elsewhere. -/
theorem weight_eq_ite (h : FreeSetting Q σ D) (hN : 1 ≤ N) (hlam0 : lam ≠ 0) (hlam : lam ≠ ⊤)
    (z : ℂ) : weight Q σ D N lam z = if Q z = ⊤ then 0 else ENNReal.ofReal (Real.exp
      (-(N * (realHat Q σ z + lam.toReal * ((Q z).toReal - realHat Q σ z))))) := by
  have h1 := h.isMinimizer.hatQ_eq z
  rw [weight, ite_eq_right hlam]
  split_ifs with hq
  · exact expWeight_top (interp_top h1 hq hlam hlam0) hN
  · exact expWeight_coe (interp_coe h1 (EReal.coe_toReal hq (h.potential.ne_bot z)).symm hlam) N

theorem measurableSet_droplet (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    MeasurableSet D := by
  rcases hset with h | h
  · rw [h.droplet]; exact Measure.isClosed_support.measurableSet
  · exact h.compact.isClosed.measurableSet

theorem isCompact_droplet (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) : IsCompact D := by
  rcases hset with h | h
  · rw [h.droplet]; exact h.equilibrium.compact
  · exact h.compact

/-- The hard weight is measurable. -/
theorem measurable_hardWeight (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) :
    Measurable (D.indicator (expWeight Q N)) := by
  have hD := measurableSet_droplet hset
  have h1 : Measurable (D.domRestrict Q) := by
    rcases hset with h | h
    · exact h.potential.lsc.measurable.comp measurable_subtypeVal
    · obtain ⟨U, hDU, hU⟩ := h.smooth
      exact (continuousOn_iff_continuous_domRestrict.1 ((Potential.IsC2On.continuousOn hU).mono hDU)).measurable
  have h2 : D.domRestrict (D.indicator (expWeight Q N)) =
      fun z ↦ EReal.exp (-((N : EReal) * D.domRestrict Q z)) := by
    funext z
    rw [domRestrict_apply, indicator_of_mem z.2]
    rfl
  have h3 : Dᶜ.domRestrict (D.indicator (expWeight Q N)) = fun _ ↦ 0 := by
    funext z
    rw [domRestrict_apply, indicator_of_notMem z.2]
  refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
  · rw [h2]
    exact EReal.measurable_exp.comp ((measurable_const.mul h1).neg)
  · rw [h3]
    exact measurable_const

/-- The weights are measurable. -/
theorem measurable_weight (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hloc : FreeSetting Q σ D ∨ lam = ⊤) (hN : 1 ≤ N) (hlam0 : lam ≠ 0) :
    Measurable (weight Q σ D N lam) := by
  by_cases hlam : lam = ⊤
  · simp only [weight, ite_eq_left hlam]
    exact measurable_hardWeight hset N
  · have h := hloc.resolve_right hlam
    have := h.equilibrium.prob
    have h1 : weight Q σ D N lam = _ := funext (weight_eq_ite h hN hlam0 hlam)
    have hQ := h.potential.lsc.measurable
    have hr : Measurable (realHat Q σ) := measurable_realHat
    rw [h1]
    exact Measurable.ite (hQ (measurableSet_singleton ⊤)) measurable_const (by fun_prop)

/-- The weights are finite. -/
theorem weight_ne_top (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hloc : FreeSetting Q σ D ∨ lam = ⊤) (hN : 1 ≤ N) (hlam0 : lam ≠ 0) (z : ℂ) :
    weight Q σ D N lam z ≠ ∞ := by
  by_cases hlam : lam = ⊤
  · rw [weight, ite_eq_left hlam]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      have hb : Q z ≠ ⊥ := by
        rcases hset with h | h
        · exact h.potential.ne_bot z
        · obtain ⟨U, hDU, hU⟩ := h.smooth
          exact (hU.2.1 z (hDU hz)).2
      by_cases ht : Q z = ⊤
      · rw [expWeight_top ht hN]; exact ENNReal.zero_ne_top
      · rw [expWeight_coe (EReal.coe_toReal ht hb).symm]; exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hz]; exact ENNReal.zero_ne_top
  · rw [weight_eq_ite (hloc.resolve_right hlam) hN hlam0 hlam]
    split_ifs
    · exact ENNReal.zero_ne_top
    · exact ENNReal.ofReal_ne_top

/-- The droplet meets an open set on which `Q` is `C²` in a set of positive area. -/
theorem exists_area_inter_ne_zero (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    ∃ U, IsC2On Q U ∧ area (D ∩ U) ≠ 0 := by
  rcases hset with h | h
  · obtain ⟨U, hDU, hU⟩ := h.smooth
    refine ⟨U, hU, fun h0 ↦ ?_⟩
    have := h.equilibrium.prob
    have hc : IsCompact D := isCompact_droplet (.inl h)
    have hne : D.Nonempty := by
      rw [h.droplet, Measure.nonempty_support_iff]
      exact IsProbabilityMeasure.ne_zero σ
    have hfr : (frontier D).Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← isClopen_iff_frontier_eq_empty, isClopen_iff, not_or]
      exact ⟨hne.ne_empty, fun hu ↦ noncompact_univ ℂ (hu ▸ hc)⟩
    obtain ⟨z, hz⟩ := hfr
    have hzD : z ∈ σ.support := h.droplet ▸ hc.isClosed.frontier_subset hz
    have h1 : 0 < σ U := (Measure.mem_support_iff_forall z).1 hzD U (hU.1.mem_nhds (hDU hz))
    have h2 : σ.restrict U univ = 0 := by
      rw [(h.density_on hU).2.1, Measure.restrict_eq_zero.2 h0, withDensity_zero_left]
      rfl
    rw [Measure.restrict_apply_univ] at h2
    exact h1.ne' h2
  · obtain ⟨U, hDU, hU⟩ := h.smooth
    exact ⟨U, hU, by rw [inter_eq_left.2 hDU]; exact h.area_pos.ne'⟩

/-- The weights do not vanish almost everywhere. -/
theorem area_weight_ne_zero (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hloc : FreeSetting Q σ D ∨ lam = ⊤) (hN : 1 ≤ N) (hlam0 : lam ≠ 0) :
    area {z | weight Q σ D N lam z ≠ 0} ≠ 0 := by
  obtain ⟨U, hU, h0⟩ := exists_area_inter_ne_zero hset
  refine fun h1 ↦ h0 (measure_mono_null (fun z hz ↦ ?_) h1)
  obtain ⟨ht, hb⟩ := hU.2.1 z hz.2
  rw [mem_ofPred_eq]
  by_cases hlam : lam = ⊤
  · rw [weight, ite_eq_left hlam, indicator_of_mem hz.1,
      expWeight_coe (EReal.coe_toReal ht hb).symm]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · rw [weight_eq_ite (hloc.resolve_right hlam) hN hlam0 hlam, ite_eq_right ht]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- Growth of `Q` as a real inequality: `Q(Z) ≥ (1 + ε) log |Z|²` near infinity (189-194). -/
theorem exists_growth (h : IsFreePotential Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in cocompact ℂ, (((1 + ε) * (2 * Real.log ‖z‖) : ℝ) : EReal) < Q z := by
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 h.growth
  have hb : 1 < b := by exact_mod_cast hb1
  refine ⟨b - 1, by linarith, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hb2,
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 1] with z h1 h2
  have h3 : 0 < Real.log (‖z‖ ^ 2) := Real.log_pos (one_lt_pow₀ h2 two_ne_zero)
  rw [EReal.lt_div_iff (by exact_mod_cast h3) (EReal.coe_ne_top _), ← EReal.coe_mul,
    Real.log_pow] at h1
  convert h1 using 2
  push_cast; ring

/-- Decay of the weights: `w_N(Z) ≤ C (1 + |Z|)^{-(2N+δ)}` almost everywhere. -/
theorem exists_weight_le (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hloc : FreeSetting Q σ D ∨ lam = ⊤) (hN : 1 ≤ N) (hlam0 : lam ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂area,
      weight Q σ D N lam z ≤ ENNReal.ofReal (C * (1 + ‖z‖) ^ (-(2 * N + δ))) := by
  -- the weight is bounded almost everywhere
  obtain ⟨P, hP, hPQ, -⟩ := exists_isMinimizer hset
  obtain ⟨m, hm⟩ := hP.exists_le_realHat
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbdd : ∀ᵐ z ∂area, weight Q σ D N lam z ≤ ENNReal.ofReal (Real.exp (-(N * m))) := by
    have h1 : ∀ᵐ z ∂area, weight Q σ D N lam z ≤ expWeight (hatQ Q σ) N z := by
      rcases hset with h | h
      · exact (variational univ (.inl ⟨h, rfl⟩)).2.2 N lam (.inl rfl)
      · rcases hloc with h' | h'
        · exact (variational univ (.inl ⟨h', rfl⟩)).2.2 N lam (.inl rfl)
        · exact (variational D (.inr ⟨h, rfl⟩)).2.2 N lam (.inr h')
    filter_upwards [h1] with z hz
    refine hz.trans ?_
    rw [expWeight_coe ((hPQ z).symm.trans (hP.hatQ_eq z))]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left (hm z) hN0
  -- it is enough to have the bound off a disc
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ →
      weight Q σ D N lam z ≤ ENNReal.ofReal (C * (1 + ‖z‖) ^ (-(2 * N + δ))) by
    obtain ⟨C, hC, δ, hδ, R, hR, h⟩ := h
    set C' := Real.exp (-(N * m)) * (1 + R) ^ (2 * N + δ)
    have hC' : 0 ≤ C' := by positivity
    refine ⟨max C C', hC.trans (le_max_left _ _), δ, hδ, ?_⟩
    filter_upwards [hbdd] with z hz
    have h1 : (0 : ℝ) ≤ (1 + ‖z‖) ^ (-(2 * N + δ)) := by positivity
    rcases lt_or_ge R ‖z‖ with hz' | hz'
    · exact (h z hz').trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h1))
    · refine hz.trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h1)
      rw [mul_assoc, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
      rw [one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  by_cases hlam : lam = ⊤
  · obtain ⟨R, hR⟩ := (isCompact_droplet hset).isBounded.exists_norm_le
    refine ⟨0, le_rfl, 1, one_pos, max R 0, le_max_right _ _, fun z hz ↦ ?_⟩
    rw [weight, ite_eq_left hlam, indicator_of_notMem fun hzD ↦
      absurd (hR z hzD) (not_le.2 ((le_max_left _ _).trans_lt hz))]
    exact zero_le
  · have h := hloc.resolve_right hlam
    set l := lam.toReal
    have hl : 0 < l := ENNReal.toReal_pos hlam0 hlam
    obtain ⟨ε, hε, hg⟩ := exists_growth h.potential
    have hlog := h.isMinimizer.tendsto_realHat_sub
    have h1 : ∀ᶠ z in cocompact ℂ,
        |realHat Q σ z - (potConst Q σ + 2 * Real.log ‖z‖)| < 1 := by
      have := hlog.eventually (Metric.ball_mem_nhds 0 one_pos)
      filter_upwards [this] with z hz
      simpa [mem_ball, Real.dist_eq] using hz
    set c := |potConst Q σ| + 1
    set K : ℝ := N * c * (1 + l) + (2 * N + 2 * N * l * ε) * Real.log 2
    have h2 : ∀ᶠ z in cocompact ℂ, weight Q σ D N lam z ≤
        ENNReal.ofReal (Real.exp K * (1 + ‖z‖) ^ (-(2 * N + 2 * N * l * ε))) := by
      filter_upwards [hg, h1, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 1]
        with z hz1 hz2 hz3
      rw [weight_eq_ite h hN hlam0 hlam]
      split_ifs with hq
      · exact zero_le
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp]
      rw [← EReal.coe_toReal hq (h.potential.ne_bot z), EReal.coe_lt_coe_iff] at hz1
      set q := (Q z).toReal
      set r := realHat Q σ z
      set L := Real.log ‖z‖
      have h3 : Real.log (1 + ‖z‖) ≤ L + Real.log 2 := by
        rw [← Real.log_mul (by positivity) two_ne_zero]
        exact Real.log_le_log (by positivity) (by linarith)
      have h4 : 2 * L - c ≤ r ∧ r ≤ 2 * L + c := by
        rw [abs_lt] at hz2
        constructor
        · linarith [hz2.1, neg_abs_le (potConst Q σ)]
        · linarith [hz2.2, le_abs_self (potConst Q σ)]
      have h5 : l * (2 * L * ε - c) ≤ l * (q - r) :=
        mul_le_mul_of_nonneg_left (by linarith [h4.2]) hl.le
      have h6 : (N : ℝ) * (2 * L - c + l * (2 * L * ε - c)) ≤ N * (r + l * (q - r)) :=
        mul_le_mul_of_nonneg_left (by linarith [h4.1]) hN0
      have h7 : (2 * N + 2 * N * l * ε) * Real.log (1 + ‖z‖) ≤
          (2 * N + 2 * N * l * ε) * (L + Real.log 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h8 : K = N * c * (1 + l) + (2 * N + 2 * N * l * ε) * Real.log 2 := rfl
      rw [h8]
      linarith
    obtain ⟨R, hR⟩ := (hasBasis_cocompact.eventually_iff.1 h2).imp fun _ ↦ id
    obtain ⟨R', hR'⟩ := hR.1.isBounded.exists_norm_le
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨Real.exp K, (Real.exp_pos _).le, 2 * N * l * ε, by positivity, max R' 0,
      le_max_right _ _, fun z hz ↦ hR.2 fun hzR ↦ ?_⟩
    exact absurd (hR' z hzR) (not_le.2 ((le_max_left _ _).trans_lt hz))

end AKMW.Processes

end
