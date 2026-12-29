module

public import AKMW.Lib.Processes.KkerPSD
public import AKMW.Lib.Processes.MomentUnique
public import TauCeti.Probability.Determinantal.ExponentialMoment

/-!
# Uniqueness of the determinantal law with kernel `K_λ`

A determinantal law with a positive semidefinite kernel whose diagonal is integrable on bounded
sets has all exponential moments of counts, so it is determined by its factorial moments.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace AKMW.Processes

open TauCeti

variable {P P' : Measure (PointMeasure ℂ)} {K : ℂ → ℂ → ℂ}

/-- A determinantal law with an almost everywhere positive semidefinite kernel with locally
integrable diagonal has a finite moment `𝔼 2^{ξ(W)}` for every bounded window `W`. -/
theorem lintegral_two_pow_count_ne_top (h : IsDeterminantal P id K area)
    (hK : IsAEPSDKernel K area)
    (hKi : ∀ W : Set ℂ, Bornology.IsBounded W →
      ∫⁻ z in W, ENNReal.ofReal (K z z).re ∂area < ∞)
    {W : Set ℂ} (hW : MeasurableSet W) (hWc : IsCompact (closure W)) :
    ∫⁻ ξ, 2 ^ (ξ.count W).toNat ∂P ≠ ∞ := by
  have h1 := h.lintegral_one_add_pow_count_le hK hW hWc
    (hKi W (isBounded_iff_isCompact_closure.2 hWc)).ne 1
  rw [ENNReal.coe_one, one_add_one_eq_two] at h1
  exact (h1.trans_lt ENNReal.ofReal_lt_top).ne

/-- A determinantal law with an almost everywhere positive semidefinite kernel with locally
integrable diagonal is determined by the kernel. -/
theorem isDeterminantal_unique (hK : IsAEPSDKernel K area)
    (hKi : ∀ W : Set ℂ, Bornology.IsBounded W →
      ∫⁻ z in W, ENNReal.ofReal (K z z).re ∂area < ∞)
    (h : IsDeterminantal P id K area) (h' : IsDeterminantal P' id K area) : P = P' := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine ext_of_factorialCountMoment (fun m n B c hB hBc hd ↦ ?_)
    (fun W hW hWc ↦ lintegral_two_pow_count_ne_top h hK hKi hW hWc)
    (fun W hW hWc ↦ lintegral_two_pow_count_ne_top h' hK hKi hW hWc)
  exact (h.lintegral_factorialCountMoment B c hB hBc hd).trans
    (h'.lintegral_factorialCountMoment B c hB hBc hd).symm

/-- N34: a determinantal law with kernel `K_λ` is unique. -/
theorem process_unique {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞)
    (h : IsDeterminantal P id (Kker S lam) area) (h' : IsDeterminantal P' id (Kker S lam) area) :
    P = P' :=
  isDeterminantal_unique (isAEPSDKernel_Kker hS lam)
    (fun _ hW ↦ lintegral_Kker_self_lt_top hS lam hW) h h'

end AKMW.Processes

end
