import ChannelUndecidability
import CapacityCharacterization
import RoteTheorem

namespace FeedbackGain

/-- No computable Boolean algorithm can decide strict operational capacity
gain from feedback for full-support rational kernels with 21 uniform states,
23 inputs, 6 outputs, and one-step state lookahead. The same lookahead is
available on both sides of the strict comparison. -/
theorem undecidable_operational_feedback_gain :
    ∀ d : ChannelKernelCode → Bool, Computable d →
      (∀ W, ∀ hW : PositiveKernelCode W,
        d W = true ↔ Operational.capacity (operationalFromKernelCode W hW) false <
          Operational.capacity (operationalFromKernelCode W hW) true) → False :=
  undecidable_operationalGain_of_PFA18 Rote.undecidable_PFA18 feedback_gain_iff

end FeedbackGain
