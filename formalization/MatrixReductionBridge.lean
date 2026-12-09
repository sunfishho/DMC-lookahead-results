import MatrixToChannelComputable
import MatrixWords
import RoteAssembly
import Mathlib.Computability.Halting

/-! Computable reduction from Rote's exact source problem to the channel
    predicate, with the capacity characterization supplied as a premise. -/

namespace FeedbackGain

open scoped Matrix

theorem toChannelMatrices_conditions (P : SourceMatrices) (ξ : PfaVector) :
    MatrixConditions (toChannelMatrices P ξ) where
  small := toChannelMatrices_entry P ξ
  row := toChannelMatrices_row P ξ
  col := toChannelMatrices_col P ξ
  leftLabel := toChannelMatrices_leftLabel P ξ
  rightLabel := toChannelMatrices_rightLabel P ξ

theorem runPfa_eq_roteRun (P : SourceMatrices) (w : Word) (x : PfaVector) :
    runPfa P w x = Rote.run P w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (P i *ᵥ x)

theorem toChannelMatrices_correct (p : Rote.PFA18) (hp : Rote.PFAValid p) :
    (∃ w : Word, applyWord (toChannelMatrices p.1 p.2) w resetVector 9 < 0) ↔
      Rote.PFAAccepts p := by
  unfold Rote.PFAAccepts
  apply exists_congr
  intro w
  let P : SourceMatrices := fun i => Matrix.of (p.1 i)
  change applyWord (toChannelMatrices P p.2) w resetVector 9 < 0 ↔
    w ≠ [] ∧ 1/18 < Rote.run P w p.2 0
  rw [← runPfa_eq_roteRun P w p.2]
  exact channelWord_negative_iff P hp.2.1 p.2 hp.2.2.2 w

def PositiveKernelCode (W : ChannelKernelCode) : Prop :=
  (∀ x s y, 0 < W x s y) ∧ ∀ x s, ∑ y, W x s y = 1

theorem toChannelKernel_valid (P : SourceMatrices) (ξ : PfaVector) :
    PositiveKernelCode (channelKernelCode (toChannelMatrices P ξ)) := by
  constructor
  · intro i s y
    exact transition_positive _ (toChannelMatrices_entry P ξ) (inputIndex i) s y
  · intro i s
    exact sum_transition (toChannelMatrices P ξ) (inputIndex i) s

/-- A decision procedure for strict gain on the rational channel tables would
    decide Rote's promised-positive stochastic threshold problem. -/
theorem undecidable_kernel_of_PFA18
    (hard : ∀ d : Rote.PFA18 → Bool, Computable d →
      (∀ p, Rote.PFAValid p → (d p = true ↔ Rote.PFAAccepts p)) → False)
    (gain : ChannelKernelCode → Prop)
    (characterize : ∀ B : ChannelMatrices, MatrixConditions B →
      (gain (channelKernelCode B) ↔ ∃ w : Word, applyWord B w resetVector 9 < 0)) :
    ∀ d : ChannelKernelCode → Bool, Computable d →
      (∀ W, PositiveKernelCode W → (d W = true ↔ gain W)) → False := by
  intro d hd hcorrect
  apply hard (fun p => d (channelKernelCode (toChannelMatrices p.1 p.2)))
    (hd.comp primrec_toChannelKernel.to_comp)
  intro p hp
  exact (hcorrect _ (toChannelKernel_valid p.1 p.2)).trans
    ((characterize _ (toChannelMatrices_conditions p.1 p.2)).trans
      (toChannelMatrices_correct p hp))

end FeedbackGain
