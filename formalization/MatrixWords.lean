import HonestUpdate

/-! The matrix computation represented in a sequence of posterior updates. -/

namespace FeedbackGain

open scoped Matrix

abbrev Word := List (Fin 2)

def applyWord (B : Matrices) (w : Word) (x : Belief) : Belief :=
  w.foldl (fun z i => B i *ᵥ z) x

@[simp] theorem applyWord_nil (B : Matrices) (x : Belief) :
    applyWord B [] x = x := rfl

@[simp] theorem applyWord_cons (B : Matrices) (i : Fin 2) (w : Word) (x : Belief) :
    applyWord B (i :: w) x = applyWord B w (B i *ᵥ x) := rfl

theorem applyWord_append (B : Matrices) (w w' : Word) (x : Belief) :
    applyWord B (w ++ w') x = applyWord B w' (applyWord B w x) := by
  simp [applyWord, List.foldl_append]

theorem applyWord_smul (B : Matrices) (w : Word) (r : ℚ) (x : Belief) :
    applyWord B w (r • x) = r • applyWord B w x := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih => simp [Matrix.mulVec_smul, ih]

theorem applyWord_add (B : Matrices) (w : Word) (x z : Belief) :
    applyWord B w (x + z) = applyWord B w x + applyWord B w z := by
  induction w generalizing x z with
  | nil => rfl
  | cons i w ih => simp [Matrix.mulVec_add, ih]

theorem applyWord_zero (B : Matrices) (w : Word) : applyWord B w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

theorem applyWord_sum {I : Type*} (B : Matrices) (w : Word) (s : Finset I) (x : I → Belief) :
    applyWord B w (∑ i ∈ s, x i) = ∑ i ∈ s, applyWord B w (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyWord_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, applyWord_add, ih]

theorem applyWord_addLabel (B : Matrices) (hB : MatrixConditions B)
    (w : Word) (r : ℚ) (x : Belief) :
    applyWord B w (x + r • stateLabel) 9 = applyWord B w x 9 := by
  cases w with
  | nil =>
    change x 9 + r * stateLabel 9 = x 9
    have hz : stateLabel 9 = 0 := rfl
    rw [hz, mul_zero, add_zero]
  | cons i w =>
    have hk : B i *ᵥ stateLabel = 0 := funext fun t => hB.rightLabel i t
    rw [applyWord_cons, applyWord_cons, Matrix.mulVec_add, Matrix.mulVec_smul,
      hk, smul_zero, add_zero]

theorem honest_step_word (B : Matrices) (hB : MatrixConditions B) (p : Belief)
    (hp : IsBelief p) (i : Fin 2) (w : Word) :
    applyWord B w (posterior B p honest (matrixOutput i) - uniformState) 9 =
      applyWord B (i :: w) (p - uniformState) 9 / 21 := by
  have he : posterior B p honest (matrixOutput i) - uniformState =
      (1/21 : ℚ) • (B i *ᵥ (p - uniformState) + eps^2 • stateLabel) := by
    funext t
    rw [Pi.sub_apply, honest_matrix_posterior hB hp]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [he, applyWord_smul, Pi.smul_apply, smul_eq_mul, applyWord_addLabel B hB, applyWord_cons]
  ring

def readoutScale (B : Matrices) (p : Belief) : ℚ :=
  (eps^3 / 672) / outputMass B p honest 2

theorem readoutScale_pos (B : Matrices) (hB : MatrixConditions B) (p : Belief)
    (hp : IsBelief p) : 0 < readoutScale B p := by
  unfold readoutScale
  have h := outputMass_pos hB hp honest 2
  norm_num [eps] at *
  positivity

theorem honest_reset_word (B : Matrices) (hB : MatrixConditions B) (p : Belief)
    (hp : IsBelief p) (w : Word) :
    applyWord B w (posterior B p honest 2 - uniformState) 9 =
      readoutScale B p * applyWord B w resetVector 9 := by
  let P := outputMass B p honest 2
  have hP : P ≠ 0 := (outputMass_pos hB hp honest 2).ne'
  have he : posterior B p honest 2 - uniformState =
      readoutScale B p • resetVector + (eps^4 * (1/21 - p 9) / (84 * P)) • stateLabel := by
    funext t
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h := honest_readout_posterior hB hp t
    change P * (posterior B p honest 2 t - uniformState t) = _ at h
    rw [show readoutScale B p = (eps^3 / 672) / P from rfl]
    apply mul_left_cancel₀ hP
    rw [h]
    field_simp [hP]
    ring
  rw [he, applyWord_addLabel B hB, applyWord_smul, Pi.smul_apply, smul_eq_mul]

def followHonest (B : Matrices) (ys : List Output) (p : Belief) : Belief :=
  ys.foldl (fun q y => posterior B q honest y) p

theorem followHonest_matrix_readout (B : Matrices) (hB : MatrixConditions B)
    (w : Word) (p : Belief) (hp : IsBelief p) :
    (followHonest B (w.map matrixOutput) p - uniformState) 9 =
      applyWord B w (p - uniformState) 9 / 21 ^ w.length := by
  induction w generalizing p with
  | nil => simp [followHonest]
  | cons i w ih =>
    change (followHonest B (w.map matrixOutput) (posterior B p honest (matrixOutput i)) -
      uniformState) 9 = _
    rw [ih _ (posterior_isBelief hB hp honest (matrixOutput i)), honest_step_word B hB p hp]
    simp [pow_succ, div_div, mul_comm]

theorem passing_history_iff (B : Matrices) (hB : MatrixConditions B) (w : Word) :
    followHonest B (2 :: w.map matrixOutput) uniformState 9 < 1/21 ↔
      applyWord B w resetVector 9 < 0 := by
  have h := followHonest_matrix_readout B hB w (posterior B uniformState honest 2)
    (posterior_isBelief hB uniform_isBelief honest 2)
  rw [honest_reset_word B hB _ uniform_isBelief w] at h
  change followHonest B (2 :: w.map matrixOutput) uniformState 9 - 1/21 =
    readoutScale B uniformState * applyWord B w resetVector 9 / 21 ^ w.length at h
  rw [← sub_neg, h, div_lt_iff₀ (by positivity), zero_mul]
  have hpos := readoutScale_pos B hB _ uniform_isBelief
  refine ⟨fun hx => ?_, mul_neg_of_pos_of_neg hpos⟩
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg hpos.le hn)) hx

end FeedbackGain
