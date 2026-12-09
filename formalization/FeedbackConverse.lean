import WordPotential
import FeedbackAchievabilityEntropy

/-! The one-use feedback converse for the constructed channel. -/

namespace FeedbackGain

set_option maxRecDepth 6000

open Achievability

variable {B : Matrices} {p : Belief}

noncomputable def riskCoefficient : ℝ := (58/4 : ℝ) * epsilon^5
noncomputable def riskAdjustment (B : Matrices) (p : Belief) : ℝ := riskCoefficient * matrixRisk B p

noncomputable def augmentedPotential (B : Matrices) (p : Belief) : ℝ :=
  max (potentialF 0) (potentialF (mean p) + riskAdjustment B p) - potentialF 0

theorem riskCoefficient_nonneg : 0 ≤ riskCoefficient := by
  unfold riskCoefficient
  have he := epsilon_pos
  positivity

theorem riskAdjustment_nonneg (hB : MatrixConditions B) (hp : IsBelief p) :
    0 ≤ riskAdjustment B p :=
  mul_nonneg riskCoefficient_nonneg (matrixRisk_nonneg hB hp)

theorem riskAdjustment_le_epsilon5 (hB : MatrixConditions B) (hp : IsBelief p) :
    riskAdjustment B p ≤ epsilon^5 := by
  unfold riskAdjustment
  calc
    _ ≤ riskCoefficient * (1/21) :=
      mul_le_mul_of_nonneg_left (matrixRisk_le hB hp) riskCoefficient_nonneg
    _ ≤ _ := by
      have he := epsilon_pos
      unfold riskCoefficient
      nlinarith [show 0 ≤ epsilon^5 by positivity]

theorem centered_le_augmented (hB : MatrixConditions B) (hp : IsBelief p) :
    centeredPotential p ≤ augmentedPotential B p := by
  unfold centeredPotential augmentedPotential
  apply sub_le_sub_right
  exact max_le_max (le_refl _) (le_add_of_nonneg_right (riskAdjustment_nonneg hB hp))

theorem augmented_le_centered_add (B : Matrices) (p : Belief)
    (hr : 0 ≤ riskAdjustment B p) :
    augmentedPotential B p ≤ centeredPotential p + riskAdjustment B p := by
  have h0 : potentialF 0 ≤ max (potentialF 0) (potentialF (mean p)) + riskAdjustment B p :=
    (le_max_left _ _).trans (le_add_of_nonneg_right hr)
  have hF : potentialF (mean p) + riskAdjustment B p ≤
      max (potentialF 0) (potentialF (mean p)) + riskAdjustment B p :=
    add_le_add_left (le_max_right _ _) _
  have h := max_le h0 hF
  unfold augmentedPotential centeredPotential
  linarith

theorem augmented_nonneg (B : Matrices) (p : Belief) :
    0 ≤ augmentedPotential B p := sub_nonneg.mpr (le_max_left _ _)

theorem augmented_uniform (hB : MatrixConditions B) : augmentedPotential B uniformState = 0 := by
  simp [augmentedPotential, mean_uniform, riskAdjustment, matrixRisk_uniform hB]

theorem augmented_of_negative (hB : MatrixConditions B) (hp : IsBelief p)
    (hu : mean p ≤ -58*eps^4/2) : augmentedPotential B p = 0 := by
  have hur : (mean p : ℝ) ≤ -58*epsilon^4/2 := by
    rw [← cast_eps]
    exact_mod_cast hu
  obtain ⟨z, hz, -, he⟩ := potentialF_mvt (mean_mem_interval hp) zero_mem_interval
  have heps := epsilon_pos
  have h₁ : 0 ≤ 0 - (mean p : ℝ) := by
    linarith only [hur, pow_nonneg heps.le 4]
  have h₂ := mul_le_mul_of_nonneg_right (potentialFPrime_bounds hz).1 h₁
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_neg hur)
    (div_nonneg heps.le (show (0 : ℝ) ≤ 4 by norm_num))
  have h₄ := riskAdjustment_le_epsilon5 hB hp
  have h₅ : epsilon^5 ≤ (epsilon/4) * -(-58*epsilon^4/2) := by
    nlinarith only [pow_nonneg heps.le 5]
  have h₆ : potentialF (mean p) + riskAdjustment B p ≤ potentialF 0 := by
    linarith only [h₂, h₃, h₄, h₅, he]
  simp [augmentedPotential, max_eq_left h₆]

theorem adjusted_augmented_le_of_centered_loss
    (hB : MatrixConditions B) (hp : IsBelief p) (f : InputTable)
    (hloss : outputDivergence B p f +
      (∑ y, (outputMass B p f y : ℝ) * centeredPotential (posterior B p f y)) -
      centeredPotential p ≤ baselineRate - epsilon^5) :
    outputDivergence B p f +
      (∑ y, (outputMass B p f y : ℝ) * augmentedPotential B (posterior B p f y)) -
      augmentedPotential B p ≤ baselineRate := by
  have hw : ∑ y, (outputMass B p f y : ℝ) = 1 := by exact_mod_cast sum_outputMass (B := B) hp f
  have he :
      (∑ y, (outputMass B p f y : ℝ) * augmentedPotential B (posterior B p f y)) ≤
        (∑ y, (outputMass B p f y : ℝ) * centeredPotential (posterior B p f y)) + epsilon^5 := by
    calc
      _ ≤ ∑ y, (outputMass B p f y : ℝ) * (centeredPotential (posterior B p f y) + epsilon^5) := by
        apply Finset.sum_le_sum
        intro y _
        have hy := posterior_isBelief hB hp f y
        exact mul_le_mul_of_nonneg_left
          ((augmented_le_centered_add _ _ (riskAdjustment_nonneg hB hy)).trans
            (add_le_add_right (riskAdjustment_le_epsilon5 hB hy) _))
          (by exact_mod_cast (outputMass_pos hB hp f y).le)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  linarith [centered_le_augmented hB hp]

theorem baseline_augmented_bound (hB : MatrixConditions B) (hp : IsBelief p) (b : Bool) :
    outputDivergence B p (baseline b) +
      (∑ y, (outputMass B p (baseline b) y : ℝ) *
        augmentedPotential B (posterior B p (baseline b) y)) -
      augmentedPotential B p ≤ baselineRate := by
  simp only [baseline_divergence hp, baseline_posterior hB hp, augmented_uniform hB,
    mul_zero, Finset.sum_const_zero, add_zero]
  exact sub_le_self _ (augmented_nonneg B p)

theorem honest_augmented_bound (hB : MatrixConditions B) (hp : IsBelief p)
    (hNo : ∀ w : Word, 0 ≤ applyWord B w resetVector 9) :
    outputDivergence B p honest +
      (∑ y, (outputMass B p honest y : ℝ) * augmentedPotential B (posterior B p honest y)) -
      augmentedPotential B p ≤ baselineRate := by
  let d (y : Output) := augmentedPotential B (posterior B p honest y) -
    centeredPotential (posterior B p honest y)
  have hdiff (i : Fin 2) : d (matrixOutput i) ≤ riskAdjustment B p / 21 := by
    have hp' := posterior_isBelief hB hp honest (matrixOutput i)
    have h := augmented_le_centered_add B _ (riskAdjustment_nonneg hB hp')
    have h₂ := mul_le_mul_of_nonneg_left (matrixRisk_honest_step hB hp i) riskCoefficient_nonneg
    unfold d riskAdjustment at *
    linarith
  have h0 := hdiff 0
  have h1 := hdiff 1
  change d 0 ≤ _ at h0
  change d 1 ≤ _ at h1
  have h2 : d 2 = 0 := by
    simp [d, augmentedPotential, centeredPotential, riskAdjustment,
      matrixRisk_honest_reset hB hp hNo]
  have h3 : d 3 = 0 := by
    simp [d, augmented_of_negative hB (posterior_isBelief hB hp honest 3) (honest_four_mean_le hB hp),
      centeredPotential_of_nonpos (posterior_isBelief hB hp honest 3) (honest_four_mean_neg hB hp).le]
  have h4 : d 4 = 0 := by
    simp [d, augmented_of_negative hB (posterior_isBelief hB hp honest 4) (honest_last_mean_le hB hp).1,
      centeredPotential_of_nonpos (posterior_isBelief hB hp honest 4) (honest_last_mean_neg hB hp).1.le]
  have h5 : d 5 = 0 := by
    simp [d, augmented_of_negative hB (posterior_isBelief hB hp honest 5) (honest_last_mean_le hB hp).2,
      centeredPotential_of_nonpos (posterior_isBelief hB hp honest 5) (honest_last_mean_neg hB hp).2.le]
  have hE : (∑ y, (outputMass B p honest y : ℝ) * d y) ≤ riskAdjustment B p / 84 := by
    have hp0 := honest_matrix_outputMass hB hp 0
    have hp1 := honest_matrix_outputMass hB hp 1
    change outputMass B p honest 0 = 1/16 at hp0
    change outputMass B p honest 1 = 3/16 at hp1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (outputMass B p honest 0 : ℝ) * d 0 + ((outputMass B p honest 1 : ℝ) * d 1 +
      ((outputMass B p honest 2 : ℝ) * d 2 + ((outputMass B p honest 3 : ℝ) * d 3 +
      ((outputMass B p honest 4 : ℝ) * d 4 + (outputMass B p honest 5 : ℝ) * d 5)))) ≤ _
    rw [hp0, hp1, h2, h3, h4, h5]
    norm_num
    linarith
  have hG : gain B p ≤ riskAdjustment B p / 2 := by
    have hr : max 0 ((1/21 : ℝ) - (p 9 : ℝ)) ≤ matrixRisk B p :=
      max_le (matrixRisk_nonneg hB hp) (matrixRisk_readout_le hB hp)
    have heps := epsilon_pos
    calc
      gain B p ≤ (58/8 : ℝ) * epsilon^5 * max 0 (1/21 - (p 9 : ℝ)) := gain_bound hB hp
      _ ≤ (58/8 : ℝ) * epsilon^5 * matrixRisk B p :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by unfold riskAdjustment riskCoefficient; ring
  have hA : potentialF (mean p) + riskAdjustment B p - potentialF 0 ≤ augmentedPotential B p :=
    sub_le_sub_right (le_max_right _ _) _
  have hsplit : (∑ y, (outputMass B p honest y : ℝ) * augmentedPotential B (posterior B p honest y)) =
      (∑ y, (outputMass B p honest y : ℝ) * centeredPotential (posterior B p honest y)) +
      ∑ y, (outputMass B p honest y : ℝ) * d y := by
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [honest_divergence hB hp, hsplit, honest_centered_expectation hB hp]
  linarith [riskAdjustment_nonneg hB hp]

end FeedbackGain
