import ZSAchievability
import ZSNonfeedback
import ZSFeedbackConverse
import OperationalClosed
import ZSCausal

/-! Exact capacities of the i.i.d. ZS channel with one-step lookahead. The
terminal constraint is the convention in which a length-n code sees only
the n states in its block. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational

/-- The no-feedback and feedback capacities, in nats per channel use. -/
theorem one_step_capacities :
    closedCapacity channel false = Real.log 2 - Real.binEntropy (1 / 4) ∧
    closedCapacity channel true = (Real.log 2 - Real.binEntropy (1 / 8)) / 2 := by
  rw [closedCapacity_eq_capacity channel false false, closedCapacity_eq_capacity channel false true]
  exact ⟨le_antisymm nonfeedback_capacity_le nonfeedback_lower,
    le_antisymm feedback_upper feedback_lower⟩

/-- The same capacities expressed in bits per channel use. -/
theorem one_step_capacities_bits :
    closedCapacity channel false / Real.log 2 = 1 - Real.binEntropy (1 / 4) / Real.log 2 ∧
    closedCapacity channel true / Real.log 2 = (1 - Real.binEntropy (1 / 8) / Real.log 2) / 2 := by
  obtain ⟨hn, hf⟩ := one_step_capacities
  rw [hn, hf]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor <;> field_simp [hlog]

theorem one_step_feedback_gain : closedCapacity channel false < closedCapacity channel true := by
  obtain ⟨hn, hf⟩ := one_step_capacities
  rw [hn, hf]
  have h := a_gt_g
  unfold a g b at h
  linarith

theorem causal_lookahead_hierarchy :
    causalCapacity channel false = causalCapacity channel true ∧
    causalCapacity channel true = closedCapacity channel false ∧
    closedCapacity channel false < closedCapacity channel true :=
  ⟨(causalCapacity_eq false).trans (causalCapacity_eq true).symm,
    (causalCapacity_eq true).trans one_step_capacities.1.symm,
    one_step_feedback_gain⟩

end FeedbackGain.ZS
