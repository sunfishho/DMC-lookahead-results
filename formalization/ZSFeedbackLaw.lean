import ZSChannel
import OperationalZeroSupport

/-! At a fixed output history, the ZS channel from the next state to the
current output is described by two probabilities. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational
open scoped BigOperators

variable {n : ℕ} (P : Policy Bool Bool Bool (n + 1)) (y : Word Bool n)

/-- Probability of output one conditional on the next state. -/
def outputOne (t : Bool) : ℝ :=
  (frontBelief channel P.dropLast y true +
    ∑ s, frontBelief channel P.dropLast y s *
      completedConditionalInput channel P y s t false true) / 2

theorem outputOne_mem (hy : 0 < policyOutputMass channel P.dropLast y) (t : Bool) :
    outputOne P y t ∈ Set.Icc
      (frontBelief channel P.dropLast y true / 2)
      ((1 + frontBelief channel P.dropLast y true) / 2) := by
  have hmass := frontBelief_sum_of_pos channel P.dropLast y hy
  have hK₀ (s : Bool) := completedConditionalInput_nonneg channel P y s t false true
  have hK₁ (s : Bool) : completedConditionalInput channel P y s t false true ≤ 1 := by
    have hsum := completedConditionalInput_sum channel P y s t false
    simp only [Fintype.sum_bool] at hsum
    linarith [completedConditionalInput_nonneg channel P y s t false false]
  have h₀ : 0 ≤ ∑ s, frontBelief channel P.dropLast y s *
      completedConditionalInput channel P y s t false true :=
    Finset.sum_nonneg fun s _ => mul_nonneg (frontBelief_nonneg _ _ _ _) (hK₀ s)
  have h₁ : (∑ s, frontBelief channel P.dropLast y s *
      completedConditionalInput channel P y s t false true) ≤ 1 := by
    rw [← hmass]
    apply Finset.sum_le_sum
    intro s _
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hK₁ s) (frontBelief_nonneg channel P.dropLast y s)
  unfold outputOne
  exact ⟨by linarith, by linarith⟩

private theorem row_true_sum (k : Bool → ℝ) (hk : ∑ x, k x = 1) (s : Bool) :
    (∑ x, k x * (channel.row x s).prob true) =
      ((if s then (1 : ℝ) else 0) + k true) / 2 := by
  simp only [Fintype.sum_bool] at hk ⊢
  cases s <;> simp [channel_row_prob] <;> linarith

theorem oneUseJoint_true (t : Bool) :
    oneUseJoint channel P y t true = outputOne P y t / 2 := by
  rw [oneUseJoint_eq_completedConditionalInput channel P y t true false, channel_prior_prob]
  simp_rw [fun s => row_true_sum (completedConditionalInput channel P y s t false)
    (completedConditionalInput_sum channel P y s t false) s]
  simp [outputOne]
  ring

theorem oneUseJoint_sum_output (hy : 0 < policyOutputMass channel P.dropLast y) (t : Bool) :
    (∑ z, oneUseJoint channel P y t z) = 1 / 2 := by
  simp_rw [fun z => oneUseJoint_eq_completedConditionalInput channel P y t z false,
    channel_prior_prob]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum (s : Bool) :
      (∑ z, ∑ x, completedConditionalInput channel P y s t false x *
        (channel.row x s).prob z) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Distribution.sum_one, mul_one]
    exact completedConditionalInput_sum channel P y s t false
  simp_rw [hsum, mul_one, frontBelief_sum_of_pos channel P.dropLast y hy]
  rw [mul_one]

theorem oneUseJoint_false (hy : 0 < policyOutputMass channel P.dropLast y) (t : Bool) :
    oneUseJoint channel P y t false = (1 - outputOne P y t) / 2 := by
  have h := oneUseJoint_sum_output P y hy t
  simp only [Fintype.sum_bool, oneUseJoint_true] at h
  linarith

theorem nextOutputProb_true :
    nextOutputProb channel P y true = (outputOne P y false + outputOne P y true) / 2 := by
  rw [nextOutputProb_eq_sum_joint]
  simp only [Fintype.sum_bool, oneUseJoint_true]
  ring

theorem nextOutputProb_false (hy : 0 < policyOutputMass channel P.dropLast y) :
    nextOutputProb channel P y false =
      ((1 - outputOne P y false) + (1 - outputOne P y true)) / 2 := by
  rw [nextOutputProb_eq_sum_joint]
  simp only [Fintype.sum_bool, oneUseJoint_false P y hy]
  ring

end FeedbackGain.ZS
