import ZSChannel
import OperationalClosed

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

end FeedbackGain.ZS
