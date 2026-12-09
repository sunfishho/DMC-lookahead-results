import MatrixToChannel
import ComputableRat
import PrimrecFinSum

/-! The reduction computes a finite table of exact rational transition
    probabilities. Primitive recursiveness refers to mathlib's encoding of
    finite tuples and the normalized rational encoding in ComputableRat. -/

namespace FeedbackGain

abbrev MatrixThresholdInstance := SourceMatrices × PfaVector

private theorem primrec_rawEntry (i : Fin 2) (j s : State) :
    Primrec (fun d : MatrixThresholdInstance => rawChannelMatrix d.1 d.2 i j s) := by
  have hP (k l : Fin 18) : Primrec (fun d : MatrixThresholdInstance => d.1 i k l) :=
    Primrec.fin_app.comp
      (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.fst (Primrec.const i))
        (Primrec.const k)) (Primrec.const l)
  have hξ (l : Fin 18) : Primrec (fun d : MatrixThresholdInstance => d.2 l) :=
    Primrec.fin_app.comp Primrec.snd (Primrec.const l)
  have hsum : Primrec (fun d : MatrixThresholdInstance => ∑ k, writeCoordinates j k *
      (∑ l, d.1 i k l * ((readCoordinates s).1 l + (readCoordinates s).2 * d.2 l))) := by
    apply Primrec.fintype_sum_fixed Primrec.rat_add
    intro k
    apply Primrec.rat_mul.comp (Primrec.const _)
    apply Primrec.fintype_sum_fixed Primrec.rat_add
    intro l
    exact Primrec.rat_mul.comp (hP k l) <|
      Primrec.rat_add.comp (Primrec.const _) (Primrec.rat_mul.comp (Primrec.const _) (hξ l))
  exact hsum.of_eq fun d => (rawChannelMatrix_formula d.1 d.2 i j s).symm

private theorem primrec_channelScale :
    Primrec (fun d : MatrixThresholdInstance => channelScale d.1 d.2) := by
  unfold channelScale
  apply Primrec.rat_div.comp (Primrec.const _)
  apply Primrec.rat_add.comp (Primrec.const _)
  unfold rawEntrySquares
  apply Primrec.fintype_sum_fixed Primrec.rat_add
  intro i
  apply Primrec.fintype_sum_fixed Primrec.rat_add
  intro j
  apply Primrec.fintype_sum_fixed Primrec.rat_add
  intro s
  exact ((Primrec.rat_mul.comp (primrec_rawEntry i j s) (primrec_rawEntry i j s)).of_eq
    fun d => (pow_two (rawChannelMatrix d.1 d.2 i j s)).symm)

theorem primrec_toChannelMatrices :
    Primrec (fun d : MatrixThresholdInstance => toChannelMatrices d.1 d.2) := by
  apply Primrec.finTuple_iff.mpr
  intro i
  apply Primrec.finTuple_iff.mpr
  intro j
  apply Primrec.finTuple_iff.mpr
  intro s
  exact Primrec.rat_mul.comp primrec_channelScale (primrec_rawEntry i j s)

theorem primrec_channelKernelCode : Primrec channelKernelCode := by
  apply Primrec.finTuple_iff.mpr
  intro i
  apply Primrec.finTuple_iff.mpr
  intro s
  apply Primrec.finTuple_iff.mpr
  intro y
  cases hx : inputIndex i with
  | inl b =>
    refine (Primrec.const (transition (fun _ => 0) (.inl b) s y)).of_eq ?_
    intro B
    simp [channelKernelCode, hx, transition]
  | inr j =>
    have hB (k : Fin 2) : Primrec (fun B : ChannelMatrices => B k j s) :=
      Primrec.fin_app.comp (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id
        (Primrec.const k)) (Primrec.const j)) (Primrec.const s)
    refine (Primrec.rat_add.comp
      (Primrec.rat_add.comp (Primrec.const (transition (fun _ => 0) (.inr j) s y))
        (Primrec.rat_mul.comp (Primrec.const (Q y * firstMatrixCoefficient y)) (hB 0)))
      (Primrec.rat_mul.comp (Primrec.const (Q y * secondMatrixCoefficient y)) (hB 1))).of_eq ?_
    intro B
    simpa only [channelKernelCode, hx] using (transition_affine B j s y).symm

theorem primrec_toChannelKernel :
    Primrec (fun d : MatrixThresholdInstance => channelKernelCode (toChannelMatrices d.1 d.2)) :=
  primrec_channelKernelCode.comp primrec_toChannelMatrices

end FeedbackGain
