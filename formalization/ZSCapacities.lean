import ZSAchievability
import ZSNonfeedback
import ZSFeedbackConverse
import OperationalClosed

/-! Exact capacities of the i.i.d. ZS channel with one-step lookahead. The
terminal constraint is the convention in which a length-n code sees only
the n states in its block. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational

/-- The no-feedback and feedback capacities, in bits per channel use. -/
theorem one_step_capacities :
    closedCapacity channel false / Real.log 2 = 1 - Real.binEntropy (1 / 4) / Real.log 2 ∧
    closedCapacity channel true / Real.log 2 = (1 - Real.binEntropy (1 / 8) / Real.log 2) / 2 := by
  rw [closedCapacity_eq_capacity channel false false, closedCapacity_eq_capacity channel false true]
  rw [le_antisymm nonfeedback_capacity_le nonfeedback_lower,
    le_antisymm feedback_upper feedback_lower]
  unfold nonfeedbackRate nonfeedbackEntropy
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor <;> field_simp [hlog]

theorem one_step_feedback_gain : closedCapacity channel false < closedCapacity channel true := by
  rw [closedCapacity_eq_capacity channel false false, closedCapacity_eq_capacity channel false true]
  refine lt_of_le_of_lt nonfeedback_capacity_le (lt_of_lt_of_le ?_ feedback_lower)
  have h := a_gt_g
  unfold a g b at h
  unfold nonfeedbackRate nonfeedbackEntropy
  linarith

end FeedbackGain.ZS
