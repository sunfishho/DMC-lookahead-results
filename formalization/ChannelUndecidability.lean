import MatrixReductionBridge
import OperationalRational

/-! The decision problem on exact rational transition tables with the uniform
    state distribution and one-step lookahead. -/

namespace FeedbackGain

def rationalFromKernelCode (W : ChannelKernelCode)
    (hW : PositiveKernelCode W) : Operational.RationalStateChannel State Input Output where
  prior := uniformState
  row x s y := W (inputIndex.symm x) s y
  prior_nonneg := uniform_isBelief.nonneg
  prior_sum := uniform_isBelief.mass
  row_nonneg x s y := (hW.1 (inputIndex.symm x) s y).le
  row_sum x s := hW.2 (inputIndex.symm x) s

def operationalFromKernelCode (W : ChannelKernelCode)
    (hW : PositiveKernelCode W) : Operational.StateChannel State Input Output :=
  (rationalFromKernelCode W hW).toStateChannel

@[simp] theorem operationalFromKernelCode_prior (W : ChannelKernelCode)
    (hW : PositiveKernelCode W) (s : State) :
    (operationalFromKernelCode W hW).prior.prob s = 1/21 := by
  change ((1/21 : ℚ) : ℝ) = 1/21
  norm_num

@[simp] theorem operationalFromKernelCode_row (W : ChannelKernelCode)
    (hW : PositiveKernelCode W) (x : Input) (s : State) (y : Output) :
    ((operationalFromKernelCode W hW).row x s).prob y =
      (W (inputIndex.symm x) s y : ℝ) := rfl

def operationalGain (W : ChannelKernelCode) : Prop :=
  ∃ hW : PositiveKernelCode W,
    Operational.capacity (operationalFromKernelCode W hW) false <
      Operational.capacity (operationalFromKernelCode W hW) true

theorem operationalGain_iff (W : ChannelKernelCode) (hW : PositiveKernelCode W) :
    operationalGain W ↔
      Operational.capacity (operationalFromKernelCode W hW) false <
        Operational.capacity (operationalFromKernelCode W hW) true :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hW, h⟩⟩

theorem channelKernelCode_valid (B : ChannelMatrices) (hB : MatrixConditions B) :
    PositiveKernelCode (channelKernelCode B) :=
  ⟨fun i s y => transition_positive B hB.small (inputIndex i) s y,
    fun i s => sum_transition B (inputIndex i) s⟩

def operationalFromMatrices (B : ChannelMatrices) (hB : MatrixConditions B) :
    Operational.StateChannel State Input Output :=
  operationalFromKernelCode (channelKernelCode B) (channelKernelCode_valid B hB)

@[simp] theorem operationalFromMatrices_row (B : ChannelMatrices) (hB : MatrixConditions B)
    (x : Input) (s : State) (y : Output) :
    ((operationalFromMatrices B hB).row x s).prob y = (transition B x s y : ℝ) := by
  simp [operationalFromMatrices]

@[simp] theorem operationalFromMatrices_prior (B : ChannelMatrices) (hB : MatrixConditions B)
    (s : State) : (operationalFromMatrices B hB).prior.prob s = 1/21 := by
  simp [operationalFromMatrices]

theorem operationalFromMatrices_eq (B : ChannelMatrices) (hB : MatrixConditions B) :
    operationalFromMatrices B hB = operationalChannel B hB := by
  unfold operationalFromMatrices operationalFromKernelCode operationalChannel
  congr 1
  simp only [rationalFromKernelCode, rationalChannel,
    Operational.RationalStateChannel.mk.injEq, true_and]
  funext x s y
  exact channelKernelCode_apply B x s y

/-- The operational formulation of the reduction. The two premises isolate
    the source undecidability theorem and the capacity characterization. -/
theorem undecidable_operationalGain_of_PFA18
    (hard : ∀ d : Rote.PFA18 → Bool, Computable d →
      (∀ p, Rote.PFAValid p → (d p = true ↔ Rote.PFAAccepts p)) → False)
    (characterize : ∀ B : ChannelMatrices, ∀ hB : MatrixConditions B,
      (Operational.capacity (operationalChannel B hB) false <
        Operational.capacity (operationalChannel B hB) true) ↔
          ∃ w : Word, applyWord B w resetVector 9 < 0) :
    ∀ d : ChannelKernelCode → Bool, Computable d →
      (∀ W, ∀ hW : PositiveKernelCode W,
        d W = true ↔ Operational.capacity (operationalFromKernelCode W hW) false <
          Operational.capacity (operationalFromKernelCode W hW) true) → False := by
  intro d hd hcorrect
  have hMat (B : ChannelMatrices) (hB : MatrixConditions B) :
      operationalGain (channelKernelCode B) ↔ ∃ w : Word, applyWord B w resetVector 9 < 0 := by
    rw [operationalGain_iff _ (channelKernelCode_valid B hB)]
    change (Operational.capacity (operationalFromMatrices B hB) false <
      Operational.capacity (operationalFromMatrices B hB) true) ↔ _
    rw [operationalFromMatrices_eq]
    exact characterize B hB
  exact undecidable_kernel_of_PFA18 hard operationalGain hMat d hd fun W hW =>
    (hcorrect W hW).trans (operationalGain_iff W hW).symm

end FeedbackGain
