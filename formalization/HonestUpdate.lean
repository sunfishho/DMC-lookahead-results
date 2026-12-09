import Posterior

/-! Posterior dynamics when the encoder supplies the next state. -/

namespace FeedbackGain

open scoped Matrix

variable {B : Matrices} {p : Belief}

theorem honest_matrix_joint (hB : MatrixConditions B) (hp : IsBelief p)
    (i : Fin 2) (t : State) :
    joint B p honest (matrixOutput i) t =
      Q (matrixOutput i) / 21 *
        (1 + eps^2 * stateLabel t + (B i *ᵥ (p - uniformState)) t) :=
  matrix_posteriorNumerator B p hp.mass hB.row i t

theorem honest_readout_joint (hp : IsBelief p) (t : State) :
    joint B p honest 2 t =
      (3/2 + eps * mean p + eps^3 * resetVector t/8 +
        eps^4 * stateLabel t * (1/21 - p 9))/84 := by
  change posteriorNumerator B p 2 t = _
  simpa [mean, resetVector, mul_comm] using readout_posteriorNumerator B p hp.mass t

theorem honest_four_joint (hp : IsBelief p) (t : State) :
    joint B p honest 3 t =
      (1/2 - eps * mean p - eps^3 * resetVector t/8 - eps^4 * stateLabel t)/84 := by
  let c : ℚ := 1/2 - eps^3 * resetVector t / 8 - eps^4 * stateLabel t
  have ht (s : State) :
      p s * transition B (.inr t) s 3 =
        (p s * c - eps * (stateLabel s * p s))/4 := by
    simp [transition, Q, integerRatios, c, resetVector]
    ring
  simp only [joint, honest, ht, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hp.mass, one_mul, mean]
  unfold c
  ring

theorem sum_resetVector : ∑ t, resetVector t = 0 := by
  simp [resetVector, Finset.sum_sub_distrib, state_moments.2.1]

theorem a_dot_resetVector : ∑ t, stateLabel t * resetVector t = 0 := by
  simp_rw [resetVector, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← pow_succ', state_moments.1, state_moments.2.2]
  ring

theorem sum_mulVec_eq_zero (hB : MatrixConditions B) (i : Fin 2) (x : Belief) :
    ∑ t, (B i *ᵥ x) t = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hB.col]

theorem a_dot_mulVec_eq_zero (hB : MatrixConditions B) (i : Fin 2) (x : Belief) :
    ∑ t, stateLabel t * (B i *ᵥ x) t = 0 := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hB.leftLabel]

theorem honest_matrix_outputMass (hB : MatrixConditions B) (hp : IsBelief p) (i : Fin 2) :
    outputMass B p honest (matrixOutput i) = Q (matrixOutput i) := by
  simp only [outputMass, honest_matrix_joint hB hp, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_mulVec_eq_zero hB, state_moments.1, mul_zero, add_zero]
  ring

theorem honest_readout_outputMass (hp : IsBelief p) :
    outputMass B p honest 2 = (3/2 + eps * mean p)/4 := by
  simp only [outputMass, honest_readout_joint hp, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_resetVector,
    state_moments.1, mul_zero, zero_mul, add_zero, zero_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem honest_four_outputMass (hp : IsBelief p) :
    outputMass B p honest 3 = (1/2 - eps * mean p)/4 := by
  simp only [outputMass, honest_four_joint hp, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_resetVector, state_moments.1, mul_zero, zero_div, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem honest_last_three_joint (t : State) :
    joint B p honest 5 t = 3 * joint B p honest 4 t := by
  have he (s : State) : transition B (.inr t) s 5 = 3 * transition B (.inr t) s 4 := by
    simp [transition, Q, integerRatios]
    ring
  simp only [joint, honest, he]
  have hm : (∑ s, p s * (3 * transition B (.inr t) s 4)) =
      3 * ∑ s, p s * transition B (.inr t) s 4 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hm]
  ring

theorem honest_last_outputMass (hB : MatrixConditions B) (hp : IsBelief p) :
    outputMass B p honest 4 = Q 4 ∧ outputMass B p honest 5 = Q 5 := by
  have he : outputMass B p honest 5 = 3 * outputMass B p honest 4 := by
    simp only [outputMass, honest_last_three_joint, ← Finset.mul_sum]
  have hs := sum_outputMass (B := B) hp honest
  have h0 := honest_matrix_outputMass hB hp 0
  have h1 := honest_matrix_outputMass hB hp 1
  change outputMass B p honest 0 = Q 0 at h0
  change outputMass B p honest 1 = Q 1 at h1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  change outputMass B p honest 0 + (outputMass B p honest 1 +
    (outputMass B p honest 2 + (outputMass B p honest 3 +
      (outputMass B p honest 4 + outputMass B p honest 5)))) = 1 at hs
  rw [h0, h1, honest_readout_outputMass hp, honest_four_outputMass hp, he] at hs
  rw [show Q 0 = 1/16 from rfl, show Q 1 = 3/16 from rfl] at hs
  change outputMass B p honest 4 = 1/16 ∧ outputMass B p honest 5 = 3/16
  constructor <;> linarith

theorem honest_matrix_posterior (hB : MatrixConditions B) (hp : IsBelief p)
    (i : Fin 2) (t : State) :
    posterior B p honest (matrixOutput i) t - uniformState t =
      (eps^2 * stateLabel t + (B i *ᵥ (p - uniformState)) t) / 21 := by
  unfold posterior
  rw [honest_matrix_joint hB hp, honest_matrix_outputMass hB hp]
  unfold uniformState
  field_simp [(Q_pos (matrixOutput i)).ne']
  ring

theorem honest_readout_posterior (hB : MatrixConditions B) (hp : IsBelief p) (t : State) :
    outputMass B p honest 2 * (posterior B p honest 2 t - uniformState t) =
      (eps^3 * resetVector t/8 + eps^4 * stateLabel t * (1/21 - p 9))/84 := by
  rw [mul_sub, posterior_weighted_eq_joint hB hp, honest_readout_joint hp,
    honest_readout_outputMass hp]
  unfold uniformState
  ring

end FeedbackGain
