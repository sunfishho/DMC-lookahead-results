import OperationalDisintegration
import Posterior
import TableMixtures

/-! Rational descriptions of operational channels. The finite conditional
weights used by the proof remain rational after any output history. -/

noncomputable section

namespace FeedbackGain.Operational

open Finset

variable {S X Y : Type} [Fintype S] [Fintype Y] {n : ℕ}

structure RationalStateChannel (S X Y : Type) [Fintype S] [Fintype Y] where
  prior : S → ℚ
  row : X → S → Y → ℚ
  prior_nonneg : ∀ s, 0 ≤ prior s
  prior_sum : ∑ s, prior s = 1
  row_nonneg : ∀ x s y, 0 ≤ row x s y
  row_sum : ∀ x s, ∑ y, row x s y = 1

namespace RationalStateChannel

def toStateChannel (W : RationalStateChannel S X Y) : StateChannel S X Y where
  prior := ⟨fun s => (W.prior s : ℝ), fun s => Rat.cast_nonneg.mpr (W.prior_nonneg s), by
    change (∑ s, (W.prior s : ℝ)) = 1
    rw [← Rat.cast_sum, W.prior_sum, Rat.cast_one]⟩
  row x s := ⟨fun y => (W.row x s y : ℝ), fun y => Rat.cast_nonneg.mpr (W.row_nonneg x s y), by
    change (∑ y, (W.row x s y : ℝ)) = 1
    rw [← Rat.cast_sum, W.row_sum, Rat.cast_one]⟩

@[simp] theorem toStateChannel_prior (W : RationalStateChannel S X Y) (s : S) :
    W.toStateChannel.prior.prob s = W.prior s := rfl

@[simp] theorem toStateChannel_row (W : RationalStateChannel S X Y) (x : X) (s : S) (y : Y) :
    (W.toStateChannel.row x s).prob y = W.row x s y := rfl

def prefixJoint (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (s : Word S (n+1)) (y : Word Y n) : ℚ :=
  (∏ i, W.prior (s i)) * ∏ i : Fin n, W.row (P.inputAt i s y) (s i.castSucc) (y i)

@[simp] theorem cast_prefixJoint (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (s : Word S (n+1)) (y : Word Y n) :
    (W.prefixJoint P s y : ℝ) = Operational.prefixJoint W.toStateChannel P s y := by
  push_cast [prefixJoint]
  rfl

def outputMass (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) : ℚ :=
  ∑ s : Word S (n+1), W.prefixJoint P s y

@[simp] theorem cast_outputMass (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) : (W.outputMass P y : ℝ) = policyOutputMass W.toStateChannel P y := by
  simp only [outputMass, Rat.cast_sum, cast_prefixJoint]
  rfl

def frontStateMass (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) : ℚ :=
  ∑ h : Word S n, W.prefixJoint P (Fin.snoc h s) y

@[simp] theorem cast_frontStateMass (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) :
    (W.frontStateMass P y s : ℝ) = Operational.frontStateMass W.toStateChannel P y s := by
  simp only [frontStateMass, Rat.cast_sum, cast_prefixJoint]
  rfl

def frontBelief (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) : ℚ := W.frontStateMass P y s / W.outputMass P y

@[simp] theorem cast_frontBelief (W : RationalStateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) :
    (W.frontBelief P y s : ℝ) = Operational.frontBelief W.toStateChannel P y s := by
  simp only [frontBelief, Rat.cast_div, cast_frontStateMass, cast_outputMass]
  rfl

def conditionalInput [DecidableEq X] (W : RationalStateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (s t : S) (x : X) : ℚ :=
  ∑ h : Word S n, (W.prefixJoint P.dropLast (Fin.snoc h s) y / W.frontStateMass P.dropLast y s) *
    (if lastInput P y h s t = x then 1 else 0)

@[simp] theorem cast_conditionalInput [DecidableEq X] (W : RationalStateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (s t : S) (x : X) :
    (W.conditionalInput P y s t x : ℝ) = Operational.conditionalInput W.toStateChannel P y s t x := by
  simp only [conditionalInput, Operational.conditionalInput, historyGivenState, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_div, cast_prefixJoint, cast_frontStateMass, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero]

end RationalStateChannel

end FeedbackGain.Operational

namespace FeedbackGain

open Operational

def rationalChannel (B : Matrices) (hB : MatrixConditions B) :
    RationalStateChannel State Input Output where
  prior := uniformState
  row := transition B
  prior_nonneg := uniform_isBelief.nonneg
  prior_sum := uniform_isBelief.mass
  row_nonneg x s y := (transition_positive B hB.small x s y).le
  row_sum := sum_transition B

def operationalChannel (B : Matrices) (hB : MatrixConditions B) :
    StateChannel State Input Output := (rationalChannel B hB).toStateChannel

@[simp] theorem operationalChannel_row (B : Matrices) (hB : MatrixConditions B)
    (x : Input) (s : State) (z : Output) :
    ((operationalChannel B hB).row x s).prob z = (transition B x s z : ℝ) := rfl

@[simp] theorem operationalChannel_prior (B : Matrices) (hB : MatrixConditions B) (s : State) :
    (operationalChannel B hB).prior.prob s = (uniformState s : ℝ) := rfl

theorem operationalChannel_fullSupport (B : Matrices) (hB : MatrixConditions B) :
    (operationalChannel B hB).fullSupport := by
  intro x s y
  change 0 < ((transition B x s y : ℚ) : ℝ)
  exact_mod_cast transition_positive B hB.small x s y

theorem operationalChannel_prior_pos (B : Matrices) (hB : MatrixConditions B) (s : State) :
    0 < (operationalChannel B hB).prior.prob s := by
  change 0 < ((1/21 : ℚ) : ℝ)
  norm_num

theorem operationalBelief_isBelief (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (y : Word Output n) :
    IsBelief ((rationalChannel B hB).frontBelief P y) := by
  constructor
  · intro s
    have hp := frontBelief_nonneg (operationalChannel B hB) P y s
    rw [operationalChannel, ← RationalStateChannel.cast_frontBelief] at hp
    exact_mod_cast hp
  · have hp := frontBelief_sum (operationalChannel B hB) (operationalChannel_fullSupport B hB) P y
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one, RationalStateChannel.cast_frontBelief,
      operationalChannel] using hp

def channelInputTable (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) : StochasticTable :=
  fun j => (rationalChannel B hB).conditionalInput P y j.1 j.2

theorem channelInputTable_nonneg (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (j : Cell) (x : Input) :
    0 ≤ channelInputTable B hB P y j x := by
  have hx := conditionalInput_nonneg (operationalChannel B hB) P y j.1 j.2 x
  rw [operationalChannel, ← RationalStateChannel.cast_conditionalInput] at hx
  exact_mod_cast hx

theorem channelInputTable_sum (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (j : Cell) :
    ∑ x, channelInputTable B hB P y j x = 1 := by
  have hmass := frontStateMass_pos (operationalChannel B hB)
    (operationalChannel_fullSupport B hB) (operationalChannel_prior_pos B hB)
    P.dropLast y j.1
  have hx := conditionalInput_sum (operationalChannel B hB) P y j.1 j.2 hmass.ne'
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_sum, Rat.cast_one, channelInputTable, operationalChannel,
    RationalStateChannel.cast_conditionalInput] using hx

theorem channelInputTable_of_lastInput (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (f : InputTable)
    (h : ∀ w : Word State n, ∀ s t, lastInput P y w s t = f s t) (j : Cell) (x : Input) :
    channelInputTable B hB P y j x = if f j.1 j.2 = x then 1 else 0 := by
  have hmass := frontStateMass_pos (operationalChannel B hB)
    (operationalChannel_fullSupport B hB) (operationalChannel_prior_pos B hB)
    P.dropLast y j.1
  apply Rat.cast_injective (α := ℝ)
  simpa only [apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero, channelInputTable, operationalChannel,
    RationalStateChannel.cast_conditionalInput] using
    conditionalInput_of_lastInput (operationalChannel B hB) P y j.1 j.2 x (f j.1 j.2)
      hmass.ne' (fun w => h w j.1 j.2)

theorem operationalJoint_eq (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (z : Output) (s : State) :
    oneUseJoint (operationalChannel B hB) P y s z =
      (mixedJoint B ((rationalChannel B hB).frontBelief P.dropLast y)
        (channelInputTable B hB P y) z s : ℝ) := by
  rw [oneUseJoint_eq _ _ _ _ _ (fun t =>
    (frontStateMass_pos (operationalChannel B hB) (operationalChannel_fullSupport B hB)
      (operationalChannel_prior_pos B hB) P.dropLast y t).ne')]
  simp only [operationalChannel, RationalStateChannel.toStateChannel_row,
    RationalStateChannel.toStateChannel_prior, rationalChannel]
  simp only [mixedJoint, channelInputTable, Rat.cast_sum, Rat.cast_mul, Rat.cast_div,
    Rat.cast_ofNat, RationalStateChannel.cast_frontBelief,
    RationalStateChannel.cast_conditionalInput]
  norm_num [uniformState, rationalChannel]
  ring

theorem operationalNextOutput_eq (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (z : Output) :
    nextOutputProb (operationalChannel B hB) P y z =
      (mixedOutputMass B ((rationalChannel B hB).frontBelief P.dropLast y)
        (channelInputTable B hB P y) z : ℝ) := by
  simp [nextOutputProb_eq_sum_joint, operationalJoint_eq, mixedOutputMass]

theorem operationalUpdatedBelief_eq (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (z : Output) :
    (rationalChannel B hB).frontBelief P (Fin.snoc y z) =
      mixedPosterior B ((rationalChannel B hB).frontBelief P.dropLast y)
        (channelInputTable B hB P y) z := by
  funext s
  apply Rat.cast_injective (α := ℝ)
  rw [RationalStateChannel.cast_frontBelief]
  change frontBelief (operationalChannel B hB) P (Fin.snoc y z) s = _
  rw [updatedBelief_eq_joint_div _ (operationalChannel_fullSupport B hB),
    operationalNextOutput_eq, operationalJoint_eq, mixedPosterior, Rat.cast_div]

/-- For a policy whose last input uses the state pair through one fixed
table, its conditional output mass and next belief are the deterministic
table updates in the rational model. -/
theorem operationalStep_of_lastInput (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (y : Word Output n) (f : InputTable)
    (h : ∀ w : Word State n, ∀ s t, lastInput P y w s t = f s t) (z : Output) :
    let p := (rationalChannel B hB).frontBelief P.dropLast y
    nextOutputProb (operationalChannel B hB) P y z = (outputMass B p f z : ℝ) ∧
      (rationalChannel B hB).frontBelief P (Fin.snoc y z) = posterior B p f z := by
  dsimp only
  have hj (t : State) :
      mixedJoint B ((rationalChannel B hB).frontBelief P.dropLast y)
        (channelInputTable B hB P y) z t =
      joint B ((rationalChannel B hB).frontBelief P.dropLast y) f z t := by
    simp [mixedJoint, joint, channelInputTable_of_lastInput B hB P y f h, ite_mul]
  have hm : mixedOutputMass B ((rationalChannel B hB).frontBelief P.dropLast y)
      (channelInputTable B hB P y) z =
      outputMass B ((rationalChannel B hB).frontBelief P.dropLast y) f z := by
    simp only [mixedOutputMass, outputMass, hj]
  constructor
  · rw [operationalNextOutput_eq, hm]
  · rw [operationalUpdatedBelief_eq]
    funext t
    simp only [mixedPosterior, posterior, hm, hj]

theorem operationalBelief_floor (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (y : Word Output n) (s : State) :
    1/126 ≤ (rationalChannel B hB).frontBelief P y s := by
  cases n with
  | zero =>
    have h := congrFun (frontBelief_zero (operationalChannel B hB) P y) s
    rw [operationalChannel, ← RationalStateChannel.cast_frontBelief] at h
    change ((rationalChannel B hB).frontBelief P y s : ℝ) = (1/21 : ℚ) at h
    have hq : (rationalChannel B hB).frontBelief P y s = (1/21 : ℚ) := by exact_mod_cast h
    rw [hq]
    norm_num
  | succ n =>
    obtain ⟨z, history, rfl⟩ : ∃ z history, Fin.snoc history z = y := by
      exact ⟨y (Fin.last n), Fin.init y, Fin.snoc_init_self y⟩
    rw [operationalUpdatedBelief_eq]
    let p := (rationalChannel B hB).frontBelief P.dropLast history
    let k := channelInputTable B hB P history
    have hp : IsBelief p := operationalBelief_isBelief B hB P.dropLast history
    have hk := channelInputTable_sum B hB P history
    have hn := channelInputTable_nonneg B hB P history
    change 1/126 ≤ mixedPosterior B p k z s
    rw [mixedPosterior_eq hB hp k hk]
    calc
      _ = ∑ f : TableChoice, posteriorTableWeight B p k z f * (1/126) := by
        rw [← Finset.sum_mul, posteriorTableWeight_sum hB hp k hn hk, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (posterior_floor hB hp _ z s)
          (posteriorTableWeight_nonneg hB hp k hn hk z f)

end FeedbackGain
