import DeterministicConverse
import PotentialConvexity
import TableMixturesKL
import OperationalConverse
import OperationalRational
import NonfeedbackConverse

/-! Transfer the one-use feedback converse to the operational code model.

Conditioning a rational channel on a finite output history gives a rational
belief. The real-valued potential below extends the potential on these
beliefs so that the general capacity converse applies directly. -/

noncomputable section

namespace FeedbackGain

open Operational
open scoped BigOperators

def operationalFeedbackPotential (B : Matrices) (r : State → ℝ) : ℝ := by
  classical
  exact if h : ∃ p : Belief, (fun s => (p s : ℝ)) = r then
    Real.log 2 * augmentedPotential B h.choose else 0

theorem operationalFeedbackPotential_cast (B : Matrices) (p : Belief) :
    operationalFeedbackPotential B (fun s => (p s : ℝ)) =
      Real.log 2 * augmentedPotential B p := by
  classical
  have h : ∃ q : Belief, (fun s => (q s : ℝ)) = fun s => (p s : ℝ) := ⟨p, rfl⟩
  rw [operationalFeedbackPotential, dif_pos h]
  have he : h.choose = p := by
    funext s
    exact Rat.cast_injective (α := ℝ) (congrFun h.choose_spec s)
  rw [he]

theorem operationalFeedbackPotential_nonneg (B : Matrices) (r : State → ℝ) :
    0 ≤ operationalFeedbackPotential B r := by
  classical
  unfold operationalFeedbackPotential
  split
  · exact mul_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le (augmented_nonneg B _)
  · exact le_rfl

private theorem operationalFeedback_step (B : Matrices) (hB : MatrixConditions B)
    (hNo : ∀ w : FeedbackGain.Word, 0 ≤ applyWord B w resetVector 9)
    {n : ℕ} (P : Policy State Input Output (n+1)) (y : Operational.Word Output n) :
    finiteKL (nextOutputProb (operationalChannel B hB) P y) referenceOutput.prob +
      (∑ z : Output, nextOutputProb (operationalChannel B hB) P y z *
        operationalFeedbackPotential B (frontBelief (operationalChannel B hB) P (Fin.snoc y z))) -
      operationalFeedbackPotential B (frontBelief (operationalChannel B hB) P.dropLast y) ≤
        baselineNats := by
  let p : Belief := (rationalChannel B hB).frontBelief P.dropLast y
  let k := channelInputTable B hB P y
  have hp : IsBelief p := operationalBelief_isBelief B hB P.dropLast y
  have hf : ∀ s, 1/126 ≤ p s := operationalBelief_floor B hB P.dropLast y
  have hn := channelInputTable_nonneg B hB P y
  have hk := channelInputTable_sum B hB P y
  have hm := mixedAdjusted_le hB hp k hn hk (augmentedPotential_convex B hB)
    (fun f z => posterior_isBelief hB hp f z) (deterministic_augmented_bound hB hp hf hNo)
  have hdist : nextOutputProb (operationalChannel B hB) P y =
      fun z => (mixedOutputMass B p k z : ℝ) :=
    funext (operationalNextOutput_eq B hB P y)
  have hb : frontBelief (operationalChannel B hB) P.dropLast y =
      fun s => (p s : ℝ) := by
    funext s
    exact ((rationalChannel B hB).cast_frontBelief P.dropLast y s).symm
  have hb' (z : Output) : frontBelief (operationalChannel B hB) P (Fin.snoc y z) =
      fun s => (mixedPosterior B p k z s : ℝ) := by
    funext s
    rw [operationalChannel, ← Operational.RationalStateChannel.cast_frontBelief,
      operationalUpdatedBelief_eq B hB P y z]
  have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_left hm hlog
  rw [mul_sub, mul_add, log_two_mul_relEntropy, Finset.mul_sum] at hh
  rw [hdist, hb, operationalFeedbackPotential_cast]
  simp only [hb', operationalFeedbackPotential_cast]
  have he :
      (∑ z : Output, Real.log 2 *
        ((mixedOutputMass B p k z : ℝ) * augmentedPotential B (mixedPosterior B p k z))) =
      ∑ z : Output, (mixedOutputMass B p k z : ℝ) *
        (Real.log 2 * augmentedPotential B (mixedPosterior B p k z)) := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hh
  exact hh

theorem feedback_capacity_le (B : Matrices) (hB : MatrixConditions B)
    (hNo : ∀ w : FeedbackGain.Word, 0 ≤ applyWord B w resetVector 9) :
    capacity (operationalChannel B hB) true ≤ baselineNats := by
  apply capacity_le_of_potential (operationalChannel B hB)
    (operationalChannel_fullSupport B hB) true referenceOutput realQ_pos
    (operationalFeedbackPotential B) baselineNats baselineNats_nonneg
  · intro r _ _
    change operationalFeedbackPotential B (fun s => (uniformState s : ℝ)) ≤ _
    rw [operationalFeedbackPotential_cast, augmented_uniform hB, mul_zero]
    exact operationalFeedbackPotential_nonneg B r
  · intro n P _ y
    exact operationalFeedback_step B hB hNo P y

end FeedbackGain
