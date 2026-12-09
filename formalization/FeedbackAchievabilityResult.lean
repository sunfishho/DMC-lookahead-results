import FeedbackAchievabilityConcrete
import FeedbackBaseline

/-! Operational feedback achievability for the six-output channel in the
case of a matrix product with negative readout. -/

namespace FeedbackGain.Achievability

open Operational

set_option maxRecDepth 2048 in
theorem feedback_capacity_strict (B : Matrices) (hB : MatrixConditions B)
    (w : FeedbackGain.Word) (hw : applyWord B w resetVector 9 < 0) :
    Real.log 2 * baselineRate < capacity (operationalChannel B hB) true := by
  obtain ⟨n, hn, P, hclosed, hP⟩ := profitable_closed_policy B hB w hw
  let W := operationalChannel B hB
  let C := Real.log 2 * baselineRate
  let base := comparisonPolicies n
  let K := blockKernel W base
  let L := policyOutputMass W P
  let p : Operational.Word Bool n → ℝ := DMC.productMass halfPrior
  let q : Operational.Word Output n → ℝ := productLaw reference
  have hp : ∀ a, 0 ≤ p a := DMC.productMass_nonneg halfPrior halfPrior_nonneg
  have hpm : ∑ a, p a = 1 := DMC.sum_productMass halfPrior halfPrior_sum
  have hKpos (a : Operational.Word Bool n) (y : Operational.Word Output n) : 0 < K a y :=
    policyOutputMass_pos W (operationalChannel_fullSupport B hB) (base a) y
  have hKmass (a : Operational.Word Bool n) : ∑ y, K a y = 1 :=
    policyOutputMass_sum W (base a)
  have hLpos (y : Operational.Word Output n) : 0 < L y :=
    policyOutputMass_pos W (operationalChannel_fullSupport B hB) P y
  have hLmass : ∑ y, L y = 1 := policyOutputMass_sum W P
  have hqpos (y : Operational.Word Output n) : 0 < q y :=
    productLaw_positive reference_positive y
  have havg : DMC.outputMass p K = q := funext (comparisonPolicies_reference B hB n)
  have hC : (∑ a, p a * DMC.divergence (K a) q) = (n : ℝ) * C := by
    simp only [show ∀ a, DMC.divergence (K a) q = (n : ℝ) * C
        from comparisonPolicies_divergence B hB n, ← Finset.sum_mul, hpm, one_mul]
  obtain ⟨θ, hθ, hθ₁, hI⟩ := DMC.information_rare_mixture_gt p K hp hpm hKpos hKmass
    L hLpos hLmass q hqpos havg ((n : ℝ) * C) hC hP
  let E : Option (Operational.Word Bool n) → Policy State Input Output n
    | none => P
    | some a => base a
  have hE (a : Option (Operational.Word Bool n)) : (E a).closed := by
    cases a with
    | none => exact hclosed
    | some a => exact comparisonPolicies_closed n a
  have heK : blockKernel W E = DMC.extendedKernel K L := by
    funext a
    cases a <;> rfl
  let r : ℝ := (C + (DMC.information (DMC.rarePrior p θ) (blockKernel W E)) / n) / 2
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hIC : C < (DMC.information (DMC.rarePrior p θ) (blockKernel W E)) / n := by
    apply (lt_div_iff₀ hnR).2
    rw [heK, mul_comm]
    exact hI
  have hrC : C < r := by dsimp [r]; linarith
  have hC0 : 0 ≤ C := by
    change 0 ≤ Real.log 2 * baselineRate
    rw [← comparisonKernel_divergence B true]
    exact finiteKL_nonneg _ _ (fun y => (comparisonKernel_pos B hB true y).le)
      (comparisonKernel_sum B true) reference_positive reference_mass
  have hr0 : 0 ≤ r := hC0.trans hrC.le
  have hrI : r * (n : ℝ) < DMC.information (DMC.rarePrior p θ) (blockKernel W E) := by
    apply (lt_div_iff₀ hnR).1
    dsimp [r]
    linarith
  have ha := achievable_of_closed_kernel W (operationalChannel_fullSupport B hB)
    0 (.inl true) E hE true (by simp) hn
    (DMC.rarePrior p θ) (DMC.rarePrior_nonneg p hp hθ.le hθ₁.le)
    (DMC.rarePrior_sum p hpm θ) r hr0 hrI
  exact hrC.trans_le (le_csSup (achievable_rates_bddAbove W true) ha)

end FeedbackGain.Achievability
