import ChannelUndecidability

namespace Rote

theorem undecidable_PFA18 :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAccepts p)) → False := by
  sorry

end Rote

namespace FeedbackGain

theorem undecidable_operational_feedback_gain :
    ∀ d : ChannelKernelCode → Bool, Computable d →
      (∀ W, ∀ hW : PositiveKernelCode W,
        d W = true ↔ Operational.capacity (operationalFromKernelCode W hW) false <
          Operational.capacity (operationalFromKernelCode W hW) true) → False := by
  sorry

end FeedbackGain
