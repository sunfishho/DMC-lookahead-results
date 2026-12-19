import ZSChannel
import OperationalDelay

namespace FeedbackGain.ZS

theorem one_step_capacities :
    Operational.closedCapacity channel false / Real.log 2 =
      1 - Real.binEntropy (1 / 4) / Real.log 2 ∧
    Operational.closedCapacity channel true / Real.log 2 =
      (1 - Real.binEntropy (1 / 8) / Real.log 2) / 2 := by
  sorry

theorem one_step_feedback_gain :
    Operational.closedCapacity channel false < Operational.closedCapacity channel true := by
  sorry

theorem one_step_delayed_feedback (d : ℕ) (hd : 1 ≤ d) :
    Operational.delayedCapacity channel d =
      if d = 1 then Operational.closedCapacity channel true
      else Operational.closedCapacity channel false := by
  sorry

end FeedbackGain.ZS
