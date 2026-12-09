import FeedbackBaseline
import NonfeedbackConverse
import OperationalFeedbackConverse
import FeedbackAchievabilityResult

namespace FeedbackGain

theorem nonfeedback_capacity_eq_baseline (B : Matrices) (hB : MatrixConditions B) :
    Operational.capacity (operationalChannel B hB) false = baselineNats :=
  le_antisymm (nonfeedback_capacity_le B hB) (baseline_capacity_lower B hB false)

theorem feedback_capacity_eq_baseline (B : Matrices) (hB : MatrixConditions B)
    (hNo : ∀ w : Word, 0 ≤ applyWord B w resetVector 9) :
    Operational.capacity (operationalChannel B hB) true = baselineNats :=
  le_antisymm (feedback_capacity_le B hB hNo) (baseline_capacity_lower B hB true)

set_option maxRecDepth 6000 in
theorem feedback_gain_iff (B : Matrices) (hB : MatrixConditions B) :
    Operational.capacity (operationalChannel B hB) false <
      Operational.capacity (operationalChannel B hB) true ↔
        ∃ w : Word, applyWord B w resetVector 9 < 0 := by
  rw [nonfeedback_capacity_eq_baseline B hB]
  constructor
  · intro h
    by_contra! hNo
    have he := feedback_capacity_eq_baseline B hB hNo
    rw [he] at h
    exact (lt_irrefl _) h
  · rintro ⟨w, hw⟩
    exact Achievability.feedback_capacity_strict B hB w hw

theorem feedback_gain_iff_nonempty (B : Matrices) (hB : MatrixConditions B) :
    Operational.capacity (operationalChannel B hB) false <
      Operational.capacity (operationalChannel B hB) true ↔
        ∃ w : Word, w ≠ [] ∧ applyWord B w resetVector 9 < 0 := by
  rw [feedback_gain_iff B hB]
  refine ⟨?_, fun ⟨w, _, h⟩ => ⟨w, h⟩⟩
  rintro ⟨w, hw⟩
  refine ⟨w, ?_, hw⟩
  rintro rfl
  change 58 - (stateLabel 9)^2 < 0 at hw
  rw [show stateLabel 9 = 0 from rfl] at hw
  norm_num at hw

end FeedbackGain
