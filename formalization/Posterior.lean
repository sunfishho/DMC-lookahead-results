import ChannelTable

/-! Exact finite-state Bayes updates. Rational beliefs suffice for all
histories of deterministic codes for this rational channel. -/

namespace FeedbackGain

open scoped Matrix

abbrev Matrices := Fin 2 → Matrix State State ℚ
abbrev InputTable := State → State → Input
abbrev Belief := State → ℚ

structure IsBelief (p : Belief) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  mass : ∑ s, p s = 1

structure MatrixConditions (B : Matrices) : Prop where
  small : ∀ i j s, |B i j s| ≤ eps^4
  row : ∀ i t, ∑ s, B i t s = 0
  col : ∀ i s, ∑ t, B i t s = 0
  leftLabel : ∀ i s, ∑ t, stateLabel t * B i t s = 0
  rightLabel : ∀ i t, (B i *ᵥ stateLabel) t = 0

theorem uniform_isBelief : IsBelief uniformState := by
  constructor
  · intro s
    norm_num [uniformState]
  · norm_num [uniformState]

def joint (B : Matrices) (p : Belief) (f : InputTable) (y : Output) (t : State) : ℚ :=
  (∑ s, p s * transition B (f s t) s y) / 21

def outputMass (B : Matrices) (p : Belief) (f : InputTable) (y : Output) : ℚ :=
  ∑ t, joint B p f y t

def posterior (B : Matrices) (p : Belief) (f : InputTable) (y : Output) : Belief :=
  fun t => joint B p f y t / outputMass B p f y

def honest : InputTable := fun _ t => .inr t
def baseline (b : Bool) : InputTable := fun _ _ => .inl b

def mean (p : Belief) : ℚ := ∑ t, stateLabel t * p t
def resetVector : Belief := fun s => 58 - stateLabel s ^ 2
def highMean : ℚ := 58 * eps^2

theorem joint_bounds {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) (y : Output) (t : State) :
    Q y / 3 / 21 ≤ joint B p f y t ∧ joint B p f y t ≤ (2 * Q y) / 21 := by
  constructor <;> unfold joint <;> apply div_le_div_of_nonneg_right _ (by norm_num)
  · rw [← one_mul (Q y / 3), ← hp.mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (transition_bounds B hB.small (f s t) s y).1 (hp.nonneg s)
  · rw [← one_mul (2 * Q y), ← hp.mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (transition_bounds B hB.small (f s t) s y).2 (hp.nonneg s)

theorem outputMass_bounds {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) (y : Output) :
    Q y / 3 ≤ outputMass B p f y ∧ outputMass B p f y ≤ 2 * Q y := by
  have lo : (∑ _t : State, Q y / 3 / 21) ≤ outputMass B p f y :=
    Finset.sum_le_sum fun t _ => (joint_bounds hB hp f y t).1
  have hi : outputMass B p f y ≤ (∑ _t : State, 2 * Q y / 21) :=
    Finset.sum_le_sum fun t _ => (joint_bounds hB hp f y t).2
  norm_num at lo hi
  constructor <;> linarith

theorem outputMass_pos {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) (y : Output) : 0 < outputMass B p f y := by
  exact lt_of_lt_of_le (div_pos (Q_pos y) (by norm_num)) (outputMass_bounds hB hp f y).1

theorem posterior_floor {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) (y : Output) (t : State) :
    1/126 ≤ posterior B p f y t := by
  unfold posterior
  apply (le_div_iff₀ (outputMass_pos hB hp f y)).2
  calc
    1/126 * outputMass B p f y ≤ 1/126 * (2 * Q y) :=
      mul_le_mul_of_nonneg_left (outputMass_bounds hB hp f y).2 (by norm_num)
    _ = Q y / 3 / 21 := by ring
    _ ≤ joint B p f y t := (joint_bounds hB hp f y t).1

theorem posterior_isBelief {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) (y : Output) : IsBelief (posterior B p f y) := by
  constructor
  · intro t
    exact le_trans (by norm_num) (posterior_floor hB hp f y t)
  · simp only [posterior, ← Finset.sum_div]
    change outputMass B p f y / outputMass B p f y = 1
    exact div_self (outputMass_pos hB hp f y).ne'

theorem sum_joint {B : Matrices} {p : Belief} (hp : IsBelief p)
    (f : InputTable) (t : State) : ∑ y, joint B p f y t = 1/21 := by
  simp only [joint, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_transition, hp.mass]

theorem sum_outputMass {B : Matrices} {p : Belief} (hp : IsBelief p)
    (f : InputTable) : ∑ y, outputMass B p f y = 1 := by
  unfold outputMass
  rw [Finset.sum_comm]
  simp [sum_joint hp]

theorem posterior_weighted_eq_joint {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) (y : Output) (t : State) :
    outputMass B p f y * posterior B p f y t = joint B p f y t := by
  unfold posterior
  field_simp [(outputMass_pos hB hp f y).ne']

theorem mean_uniform : mean uniformState = 0 := by
  simp [mean, uniformState, ← Finset.sum_mul, state_moments.1]

theorem weighted_mean_eq_zero {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) :
    ∑ y, outputMass B p f y * mean (posterior B p f y) = 0 := by
  simp only [mean, Finset.mul_sum]
  simp_rw [mul_left_comm (outputMass B p f _) (stateLabel _),
    posterior_weighted_eq_joint hB hp]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_joint hp, ← Finset.sum_mul, state_moments.1]

theorem baseline_joint (B : Matrices) {p : Belief} (hp : IsBelief p) (b : Bool)
    (y : Output) (t : State) :
    joint B p (baseline b) y t = Q y * baselineRatios (if b then 1 else -1) y / 21 := by
  simp [joint, baseline, transition, ← Finset.sum_mul, hp.mass]

theorem baseline_outputMass (B : Matrices) {p : Belief} (hp : IsBelief p) (b : Bool)
    (y : Output) : outputMass B p (baseline b) y =
      Q y * baselineRatios (if b then 1 else -1) y := by
  simp [outputMass, baseline_joint B hp]
  ring

theorem baseline_posterior {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (b : Bool) (y : Output) :
    posterior B p (baseline b) y = uniformState := by
  have hn := (outputMass_pos hB hp (baseline b) y).ne'
  funext t
  unfold posterior
  rw [baseline_joint B hp, ← baseline_outputMass B hp]
  unfold uniformState
  field_simp

end FeedbackGain
