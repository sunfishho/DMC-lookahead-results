import HonestUpdate

/-! Conditional state means for the next-state input, and the sign of
the readout and stopping outputs. -/

namespace FeedbackGain

open scoped Matrix

variable {B : Matrices} {p : Belief}

private theorem mul_negative_iff {a b : ℚ} (ha : 0 < a) : a*b < 0 ↔ b < 0 := by
  refine ⟨fun h => ?_, mul_neg_of_pos_of_neg ha⟩
  by_contra! hb
  exact (not_lt_of_ge (mul_nonneg ha.le hb)) h

theorem outputMass_mul_mean_eq {f : InputTable} (hB : MatrixConditions B) (hp : IsBelief p)
    (y : Output) : outputMass B p f y * mean (posterior B p f y) =
      ∑ t, stateLabel t * joint B p f y t := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_left_comm, posterior_weighted_eq_joint hB hp]

theorem honest_matrix_mean (hB : MatrixConditions B) (hp : IsBelief p) (i : Fin 2) :
    mean (posterior B p honest (matrixOutput i)) = highMean := by
  have he (t : State) : posterior B p honest (matrixOutput i) t =
      uniformState t +
        (eps^2 * stateLabel t + (B i *ᵥ (p - uniformState)) t) / 21 := by
    have h := honest_matrix_posterior hB hp i t
    linarith
  unfold mean
  simp_rw [he, mul_add, ← mul_div_assoc, mul_add]
  have hU : ∑ t, stateLabel t * uniformState t = 0 := mean_uniform
  simp only [Finset.sum_add_distrib, ← Finset.sum_div,
    hU, a_dot_mulVec_eq_zero hB, add_zero, zero_add]
  have h (t : State) : stateLabel t * (eps^2 * stateLabel t) = eps^2 * stateLabel t ^ 2 := by ring
  simp only [h, ← Finset.mul_sum, state_moments.2.1, highMean]
  ring

theorem honest_three_weighted_mean (hB : MatrixConditions B) (hp : IsBelief p) :
    outputMass B p honest 2 * mean (posterior B p honest 2) =
      58 * eps^4 * (1/21 - p 9) / 4 := by
  rw [outputMass_mul_mean_eq hB hp]
  simp_rw [honest_readout_joint hp, ← mul_div_assoc, mul_add]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  have ha : ∑ t, stateLabel t * (3/2) = 0 := by
    rw [← Finset.sum_mul, state_moments.1, zero_mul]
  have ha' : ∑ t, stateLabel t * (eps * mean p) = 0 := by
    rw [← Finset.sum_mul, state_moments.1, zero_mul]
  have hb : ∑ t, stateLabel t * (eps^3 * resetVector t / 8) = 0 := by
    have he (t : State) : stateLabel t * (eps^3 * resetVector t / 8) =
      (eps^3 / 8) * (stateLabel t * resetVector t) := by ring
    simp only [he, ← Finset.mul_sum, a_dot_resetVector, mul_zero]
  have hc : ∑ t, stateLabel t * (eps^4 * stateLabel t * (1/21 - p 9)) =
      (eps^4 * (1/21 - p 9)) * (21 * 58) := by
    have he (t : State) : stateLabel t * (eps^4 * stateLabel t * (1/21 - p 9)) =
      (eps^4 * (1/21 - p 9)) * stateLabel t ^ 2 := by ring
    simp only [he, ← Finset.mul_sum, state_moments.2.1]
  rw [ha, ha', hb, hc]
  ring

theorem honest_four_weighted_mean (hB : MatrixConditions B) (hp : IsBelief p) :
    outputMass B p honest 3 * mean (posterior B p honest 3) = -58 * eps^4 / 4 := by
  rw [outputMass_mul_mean_eq hB hp]
  simp_rw [honest_four_joint hp, ← mul_div_assoc, mul_sub]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  have ha : ∑ t, stateLabel t * (1/2) = 0 := by
    rw [← Finset.sum_mul, state_moments.1, zero_mul]
  have hb : ∑ t, stateLabel t * (eps * mean p) = 0 := by
    rw [← Finset.sum_mul, state_moments.1, zero_mul]
  have hc : ∑ t, stateLabel t * (eps^3 * resetVector t / 8) = 0 := by
    have he (t : State) : stateLabel t * (eps^3 * resetVector t / 8) =
      (eps^3 / 8) * (stateLabel t * resetVector t) := by ring
    simp only [he, ← Finset.mul_sum, a_dot_resetVector, mul_zero]
  have hd : ∑ t, stateLabel t * (eps^4 * stateLabel t) = eps^4 * (21 * 58) := by
    have he (t : State) : stateLabel t * (eps^4 * stateLabel t) =
      eps^4 * stateLabel t ^ 2 := by ring
    simp only [he, ← Finset.mul_sum, state_moments.2.1]
  rw [ha, hb, hc, hd]
  ring

theorem honest_three_mean_pos_iff (hB : MatrixConditions B) (hp : IsBelief p) :
    0 < mean (posterior B p honest 2) ↔ p 9 < 1/21 := by
  have hP := outputMass_pos hB hp honest 2
  rw [← mul_pos_iff_of_pos_left hP, honest_three_weighted_mean hB hp]
  rw [div_pos_iff_of_pos_right (by norm_num), mul_pos_iff_of_pos_left (by norm_num [eps]), sub_pos]

theorem honest_four_mean_neg (hB : MatrixConditions B) (hp : IsBelief p) :
    mean (posterior B p honest 3) < 0 := by
  have hP := outputMass_pos hB hp honest 3
  rw [← mul_negative_iff hP, honest_four_weighted_mean hB hp]
  norm_num [eps]

theorem honest_four_mean_le (hB : MatrixConditions B) (hp : IsBelief p) :
    mean (posterior B p honest 3) ≤ -58 * eps^4 / 2 := by
  have hP := outputMass_pos hB hp honest 3
  apply le_of_not_gt
  intro hn
  have hmul := mul_lt_mul_of_pos_left hn hP
  rw [honest_four_weighted_mean hB hp] at hmul
  have hq := (outputMass_bounds hB hp honest 3).2
  rw [show Q 3 = 1/4 from rfl] at hq
  have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ 58*eps^4/2 by positivity)
  linarith

theorem honest_last_mean_le (hB : MatrixConditions B) (hp : IsBelief p) :
    mean (posterior B p honest 4) ≤ -58*eps^4/2 ∧
      mean (posterior B p honest 5) ≤ -58*eps^4/2 := by
  let score (y : Output) := outputMass B p honest y * mean (posterior B p honest y)
  have h5 : score 5 = 3 * score 4 := by
    unfold score
    rw [outputMass_mul_mean_eq hB hp, outputMass_mul_mean_eq hB hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [honest_last_three_joint]
    ring
  have h0 : score 0 = highMean/16 := by
    unfold score
    have h := honest_matrix_mean hB hp 0
    have h' := honest_matrix_outputMass hB hp 0
    change mean (posterior B p honest 0) = _ at h
    change outputMass B p honest 0 = 1/16 at h'
    rw [h, h']
    ring
  have h1 : score 1 = 3 * highMean/16 := by
    unfold score
    have h := honest_matrix_mean hB hp 1
    have h' := honest_matrix_outputMass hB hp 1
    change mean (posterior B p honest 1) = _ at h
    change outputMass B p honest 1 = 3/16 at h'
    rw [h, h']
    ring
  have h2 : score 2 = 58 * eps^4 * (1/21-p 9)/4 :=
    honest_three_weighted_mean hB hp
  have h3 : score 3 = -58*eps^4/4 := honest_four_weighted_mean hB hp
  have ht : ∑ y, score y = 0 := weighted_mean_eq_zero hB hp honest
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
  change score 0 + (score 1 + (score 2 + (score 3 + (score 4 + score 5)))) = 0 at ht
  rw [h0, h1, h2, h3, h5] at ht
  have hu : p 9 ≤ 1 := by
    rw [← hp.mass]
    exact Finset.single_le_sum (f := p) (fun s _ => hp.nonneg s) (Finset.mem_univ 9)
  have hs : score 4 ≤ (-58 * eps^4/2) / 16 := by
    norm_num [highMean, eps] at ht
    norm_num [eps]
    linarith
  have hs' : score 5 ≤ 3*((-58 * eps^4/2) / 16) := by rw [h5]; linarith
  have h4 := (honest_last_outputMass hB hp).1
  have h5' := (honest_last_outputMass hB hp).2
  change outputMass B p honest 4 = 1/16 at h4
  change outputMass B p honest 5 = 3/16 at h5'
  dsimp [score] at hs hs'
  rw [h4] at hs
  rw [h5'] at hs'
  exact ⟨by linarith, by linarith⟩

theorem honest_last_mean_neg (hB : MatrixConditions B) (hp : IsBelief p) :
    mean (posterior B p honest 4) < 0 ∧ mean (posterior B p honest 5) < 0 := by
  have h := honest_last_mean_le hB hp
  have ht : -58 * eps^4 / 2 < 0 := by norm_num [eps]
  exact ⟨h.1.trans_lt ht, h.2.trans_lt ht⟩

end FeedbackGain
