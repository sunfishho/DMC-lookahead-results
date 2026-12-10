import ZSFeedbackLaw
import ZSFeedbackBound

/-! The scalar entropy bound gives a converse for arbitrary feedback codes
through the operational KL chain rule. The KL potential is the negative
of the entropy potential. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational
open scoped BigOperators

/-- For a history of length `n`, the two beliefs are for states `Sₙ₊₁`
and `Sₙ₊₂` in the paper's one-based notation. -/
private theorem feedback_step {n : ℕ} (P : Policy Bool Bool Bool (n + 1)) (y : Word Bool n)
    (hy : 0 < policyOutputMass channel P.dropLast y) :
    finiteKL (nextOutputProb channel P y) fairBit.prob +
      (∑ z, nextOutputProb channel P y z * (-V (frontBelief channel P (Fin.snoc y z) true))) -
      (-V (frontBelief channel P.dropLast y true)) ≤ Real.log 2 - g := by
  let p := frontBelief channel P.dropLast y true
  let q0 := outputOne P y false
  let q1 := outputOne P y true
  have hsum := frontBelief_sum_of_pos channel P.dropLast y hy
  simp only [Fintype.sum_bool] at hsum
  have hp : p ∈ Set.Icc 0 1 := ⟨frontBelief_nonneg _ _ _ _, by
    dsimp [p]
    linarith [frontBelief_nonneg channel P.dropLast y false]⟩
  have hq0 := outputOne_mem P y hy false
  have hq1 := outputOne_mem P y hy true
  have hq0' : q0 ∈ Set.Icc 0 1 := ⟨by linarith [hp.1, hq0.1], by linarith [hp.2, hq0.2]⟩
  have hq1' : q1 ∈ Set.Icc 0 1 := ⟨by linarith [hp.1, hq1.1], by linarith [hp.2, hq1.2]⟩
  have htrue : nextOutputProb channel P y true = (q0 + q1) / 2 :=
    nextOutputProb_true P y
  have hfalse : nextOutputProb channel P y false = 1 - (q0 + q1) / 2 := by
    rw [nextOutputProb_false P y hy]
    dsimp [q0, q1]
    ring
  have hpostTrue : frontBelief channel P (Fin.snoc y true) true = q1 / (q0 + q1) := by
    rw [updatedBelief_eq_joint_div_zeroSupport, oneUseJoint_true, htrue]
    exact div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) q1 (q0 + q1)
  have hpostFalse : frontBelief channel P (Fin.snoc y false) true =
      (1 - q1) / (2 - q0 - q1) := by
    rw [updatedBelief_eq_joint_div_zeroSupport, oneUseJoint_false P y hy, hfalse,
      show 1 - (q0 + q1) / 2 = (2 - q0 - q1) / 2 by ring]
    exact div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) (1 - q1) (2 - q0 - q1)
  have h := oneUseEntropy_ge p q0 q1 hp hq0 hq1
  rw [oneUseEntropy_bayes q0 q1 hq0' hq1'] at h
  rw [bitKL_eq _ (nextOutputProb_sum_of_pos channel P y hy)]
  simp only [Fintype.sum_bool, hpostTrue, hpostFalse, htrue, hfalse, mul_neg]
  linarith only [h]

/-- Feedback capacity is at most the rate of the two-use parity scheme. -/
theorem feedback_upper :
    capacity channel true ≤ (Real.log 2 - Real.binEntropy (1 / 8)) / 2 := by
  rw [show (Real.log 2 - Real.binEntropy (1 / 8)) / 2 = Real.log 2 - g by
    unfold g b
    ring]
  apply capacity_le_of_potential_zeroSupport channel true fairBit fairBit_pos
    (fun p : Bool → ℝ => -V (p true))
  · unfold g b
    linarith [Real.binEntropy_le_log_two (p := (1 / 8 : ℝ))]
  · intro p _ _
    change -V (1 / 2) ≤ -V (p true)
    rw [V_half]
    exact neg_le_neg (V_le_g _)
  · intro n P _ y hy
    exact feedback_step P y hy

end FeedbackGain.ZS
