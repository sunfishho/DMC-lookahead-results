import OperationalBaseline
import OperationalRational
import FeedbackAchievabilityEntropy

/-! The baseline coding ensemble of the six-output channel. -/

namespace FeedbackGain

open Operational
open scoped BigOperators Classical

noncomputable section

def comparisonKernel (b : Bool) (y : Output) : ℝ :=
  (Q y * baselineRatios (if b then 1 else -1) y : ℚ)

theorem comparisonKernel_pos (B : Matrices) (hB : MatrixConditions B) (b : Bool) (y : Output) :
    0 < comparisonKernel b y := by
  change 0 < (transition B (.inl b) 0 y : ℝ)
  exact_mod_cast transition_positive B hB.small (.inl b) 0 y

theorem comparisonKernel_sum (B : Matrices) (b : Bool) :
    ∑ y, comparisonKernel b y = 1 := by
  change ∑ y, (transition B (.inl b) 0 y : ℝ) = 1
  exact_mod_cast sum_transition B (.inl b) 0

theorem comparisonKernel_row (B : Matrices) (hB : MatrixConditions B) (b : Bool) (s : State)
    (y : Output) : ((operationalChannel B hB).row (.inl b) s).prob y = comparisonKernel b y :=
  rfl

theorem comparisonKernel_reference : DMC.outputMass halfPrior comparisonKernel =
    (fun y => (Q y : ℝ)) := by
  funext y
  fin_cases y <;> norm_num [DMC.outputMass, halfPrior, comparisonKernel, Fintype.sum_bool,
    baselineRatios, Q] <;> ring

theorem comparisonKernel_divergence (B : Matrices) (b : Bool) :
    DMC.divergence (comparisonKernel b) (fun y => (Q y : ℝ)) =
      Real.log 2 * Achievability.baselineRate := by
  have h := Achievability.baseline_divergence_nats (B := B) uniform_isBelief b
  simp only [baseline_outputMass B uniform_isBelief] at h
  exact h

theorem baseline_capacity_lower (B : Matrices) (hB : MatrixConditions B) (fb : Bool) :
    Real.log 2 * Achievability.baselineRate ≤ capacity (operationalChannel B hB) fb := by
  exact baseline_le_capacity (operationalChannel B hB) (operationalChannel_fullSupport B hB)
    0 (.inl false) Sum.inl fb comparisonKernel (comparisonKernel_row B hB)
    (fun y => (Q y : ℝ)) (fun y => Rat.cast_pos.mpr (Q_pos y)) comparisonKernel_reference _
    (comparisonKernel_divergence B)

def comparisonPolicies (n : ℕ) (b : Word Bool n) : Policy State Input Output n :=
  baselinePolicies Sum.inl b

theorem comparisonPolicies_closed (n : ℕ) (b : Word Bool n) :
    (comparisonPolicies n b).closed := baselinePolicies_closed _ _

theorem comparisonPolicies_reference (B : Matrices) (hB : MatrixConditions B)
    (n : ℕ) (y : Word Output n) :
    ∑ b, DMC.productMass halfPrior b *
      policyOutputMass (operationalChannel B hB) (comparisonPolicies n b) y =
      DMC.productMass (fun z => (Q z : ℝ)) y :=
  baselinePolicies_mean (operationalChannel B hB) Sum.inl comparisonKernel
    (comparisonKernel_row B hB) _ comparisonKernel_reference y

theorem comparisonPolicies_divergence (B : Matrices) (hB : MatrixConditions B)
    (n : ℕ) (b : Word Bool n) :
    finiteKL (policyOutputMass (operationalChannel B hB) (comparisonPolicies n b))
      (DMC.productMass (fun z => (Q z : ℝ))) = (n : ℝ) * (Real.log 2 * Achievability.baselineRate) :=
  baselinePolicies_divergence (operationalChannel B hB) Sum.inl comparisonKernel
    (comparisonKernel_row B hB) (comparisonKernel_pos B hB) (comparisonKernel_sum B)
    _ (fun y => Rat.cast_pos.mpr (Q_pos y)) _ (comparisonKernel_divergence B) b

end

end FeedbackGain
