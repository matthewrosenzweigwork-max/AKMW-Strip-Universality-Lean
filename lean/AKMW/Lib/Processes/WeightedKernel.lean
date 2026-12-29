module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import AKMW.Defs.DetK

/-!
# Kernels with a weight

The kernels `√(m(z) m(v)) L(z, v)` with a nonnegative weight `m` and a positive semidefinite factor
`L` (paper 1630-1649): determinants, Hadamard's inequality, and locally uniform convergence of the
determinants.
-/

open Filter Topology Set Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace AKMW.Processes

/-- The kernel `√(m(z) m(v)) L(z, v)`. -/
def weightedKernel (m : ℂ → ℝ) (L : ℂ → ℂ → ℂ) (z v : ℂ) : ℂ :=
  (Real.sqrt (m z * m v) : ℂ) * L z v

/-- Positive semidefinite kernels, tested at every tuple of points. -/
def IsPSD (K : ℂ → ℂ → ℂ) : Prop :=
  ∀ (k : ℕ) (z : Fin k → ℂ), (Matrix.of fun i j ↦ K (z i) (z j)).PosSemidef

variable {m : ℂ → ℝ} {L K : ℂ → ℂ → ℂ} {k : ℕ}

theorem weightedKernel_matrix (hm : ∀ z, 0 ≤ m z) (L : ℂ → ℂ → ℂ) (z : Fin k → ℂ) :
    (Matrix.of fun i j ↦ weightedKernel m L (z i) (z j)) =
      diagonal (fun i ↦ (Real.sqrt (m (z i)) : ℂ)) * (Matrix.of fun i j ↦ L (z i) (z j)) *
        diagonal fun i ↦ (Real.sqrt (m (z i)) : ℂ) := by
  ext i j
  rw [mul_diagonal, diagonal_mul, of_apply, of_apply, weightedKernel, Real.sqrt_mul (hm _)]
  push_cast; ring

/-- The determinants of a weighted kernel. -/
theorem detK_weightedKernel (hm : ∀ z, 0 ≤ m z) (L : ℂ → ℂ → ℂ) (z : Fin k → ℂ) :
    detK (weightedKernel m L) k z = (∏ i, m (z i)) * detK L k z := by
  have h1 : (∏ i, (Real.sqrt (m (z i)) : ℂ)) * ∏ i, (Real.sqrt (m (z i)) : ℂ) =
      ((∏ i, m (z i) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hm _)]
  rw [detK, detK, weightedKernel_matrix hm, det_mul, det_mul, det_diagonal, mul_right_comm, h1,
    Complex.re_ofReal_mul]

/-- A weighted kernel is positive semidefinite if its factor is. -/
theorem IsPSD.weightedKernel (hL : IsPSD L) (hm : ∀ z, 0 ≤ m z) :
    IsPSD (weightedKernel m L) := by
  intro k z
  rw [weightedKernel_matrix hm]
  have h1 := (hL k z).mul_mul_conjTranspose_same
    (diagonal fun i ↦ (Real.sqrt (m (z i)) : ℂ))
  have h2 : (diagonal fun i ↦ (Real.sqrt (m (z i)) : ℂ))ᴴ =
      diagonal fun i ↦ (Real.sqrt (m (z i)) : ℂ) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rwa [h2] at h1

theorem re_weightedKernel_self (hm : ∀ z, 0 ≤ m z) (L : ℂ → ℂ → ℂ) (z : ℂ) :
    (weightedKernel m L z z).re = m z * (L z z).re := by
  rw [weightedKernel, Real.sqrt_mul_self (hm z), Complex.re_ofReal_mul]

theorem IsPSD.re_self_nonneg (hK : IsPSD K) (z : ℂ) : 0 ≤ (K z z).re := by
  have h := (hK 1 fun _ ↦ z).diag_nonneg (i := 0)
  exact (Complex.nonneg_iff.1 h).1

theorem IsPSD.detK_nonneg (hK : IsPSD K) (k : ℕ) (z : Fin k → ℂ) : 0 ≤ detK K k z :=
  (Complex.nonneg_iff.1 (hK k z).det_nonneg).1

/-- Hadamard's inequality (1646-1647). -/
theorem IsPSD.abs_detK_le (hK : IsPSD K) {C : ℝ} (z : Fin k → ℂ)
    (hC : ∀ i, (K (z i) (z i)).re ≤ C) : |detK K k z| ≤ C ^ k := by
  rw [abs_of_nonneg (hK.detK_nonneg k z)]
  refine ((hK k z).re_det_le_prod_re_diag).trans ?_
  refine (Finset.prod_le_prod₀ (fun i _ ↦ hK.re_self_nonneg (z i)) fun i _ ↦ hC i).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Locally uniform convergence to a continuous function is convergence along `p × 𝓝 x`. -/
theorem tendstoLocallyUniformlyOn_iff_tendsto {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (hf : ContinuousOn f s) : TendstoLocallyUniformlyOn F f p s ↔
      ∀ x ∈ s, Tendsto (fun y : ι × α ↦ F y.1 y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx ↦ ?_
  have h1 : Tendsto (fun y : ι × α ↦ f y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  exact ⟨fun h ↦ h1.congr_uniformity h,
    fun h ↦ (h1.prodMk_nhds h).mono_right (nhds_le_uniformity _)⟩

variable {Λ : ℂ → ℂ → ℂ} {Ls : ℕ → ℂ → ℂ → ℂ}

theorem continuous_detK (hΛ : Continuous fun x : ℂ × ℂ ↦ Λ x.1 x.2) (k : ℕ) :
    Continuous (detK Λ k) := by
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact hΛ.comp (g := fun x : ℂ × ℂ ↦ Λ x.1 x.2) (f := fun z : Fin k → ℂ ↦ (z i, z j))
    ((continuous_apply i).prodMk (continuous_apply j))

/-- Determinants of locally uniformly convergent kernels converge locally uniformly. -/
theorem tendstoLocallyUniformly_detK
    (h : TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦ Ls j x.1 x.2) (fun x ↦ Λ x.1 x.2) atTop)
    (hΛ : Continuous fun x : ℂ × ℂ ↦ Λ x.1 x.2) (k : ℕ) :
    TendstoLocallyUniformly (fun j ↦ detK (Ls j) k) (detK Λ k) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_tendsto hΛ.continuousOn] at h
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_tendsto (continuous_detK hΛ k).continuousOn]
  intro x _
  rw [nhdsWithin_univ]
  have h1 : Continuous fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det.re :=
    Complex.continuous_re.comp (Continuous.matrix_det continuous_id)
  refine (h1.tendsto (Matrix.of fun i l ↦ Λ (x i) (x l))).comp
    (f := fun y : ℕ × (Fin k → ℂ) ↦ Matrix.of fun i l ↦ Ls y.1 (y.2 i) (y.2 l)) ?_
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun l ↦ ?_
  have h2 := h (x i, x l) (mem_univ _)
  rw [nhdsWithin_univ] at h2
  exact h2.comp (tendsto_fst.prodMk
    ((((continuous_apply i).prodMk (continuous_apply l)).tendsto x).comp tendsto_snd))

/-- A pointwise limit of positive semidefinite kernels is positive semidefinite. -/
theorem isPSD_of_tendsto (hL : ∀ᶠ j in atTop, IsPSD (Ls j))
    (h : ∀ z v, Tendsto (fun j ↦ Ls j z v) atTop (𝓝 (Λ z v))) : IsPSD Λ := by
  intro k z
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto
    (f := fun j ↦ Matrix.of fun i l ↦ Ls j (z i) (z l)) (b := atTop) ?_
    (hL.mono fun j hj ↦ hj k z)
  exact tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun l ↦ h (z i) (z l)

/-- Difference of two products of numbers in `[0, B]`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ B) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ B ^ s.card * ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi]
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have h1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    have h2 : |∏ j ∈ s, b j| ≤ B ^ s.card := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hb j).1), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ ↦ (hb j).1) fun j _ ↦ (hb j).2
    have h3 : (0 : ℝ) ≤ ∑ j ∈ s, |a j - b j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h4 : B ^ s.card ≤ B ^ (s.card + 1) := pow_le_pow_right₀ hB (Nat.le_succ _)
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ha i).1]
    calc a i * |∏ j ∈ s, a j - ∏ j ∈ s, b j| + |a i - b i| * |∏ j ∈ s, b j|
        ≤ B * (B ^ s.card * ∑ j ∈ s, |a j - b j|) + |a i - b i| * B ^ (s.card + 1) :=
          add_le_add (mul_le_mul (ha i).2 ih (abs_nonneg _) hB0)
            (mul_le_mul_of_nonneg_left (h2.trans h4) (abs_nonneg _))
      _ = B ^ (s.card + 1) * (|a i - b i| + ∑ j ∈ s, |a j - b j|) := by ring

end AKMW.Processes

end
