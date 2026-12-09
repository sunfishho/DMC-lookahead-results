import FeedbackConverse
import OneUseBounds
import MixedBounds

namespace FeedbackGain

open Achievability

private theorem baselineC_eq_baselineRate : baselineC = baselineRate := by
  have he : (highMean : ℝ) = 58*epsilon^2 := by
    unfold highMean
    push_cast
    rw [cast_eps]
  unfold baselineC baselineRate
  rw [he]
  ring

theorem basePotential_eq_centered (p : Belief) (hp : IsBelief p) :
    basePotential (mean p : ℝ) = centeredPotential p + potentialF 0 := by
  rw [basePotential_eq_max (mean_mem_interval hp)]
  unfold centeredPotential
  ring

theorem baselineRate_ge_F0 : potentialF 0 ≤ baselineRate := by
  have h := potentialF_strictMono.monotoneOn zero_mem_interval
    highMean_mem_interval highMean_nonneg
  unfold baselineRate
  linarith

theorem sum_cast_outputMass {B : Matrices} {p : Belief} (hp : IsBelief p) (f : InputTable) :
    ∑ y, (outputMass B p f y : ℝ) = 1 := by exact_mod_cast sum_outputMass (B := B) hp f

set_option maxRecDepth 6000 in
theorem integer_centered_loss {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s) (J : Table)
    (hne : ∃ s t, J s t ≠ t) :
    outputDivergence B p (integerTable J) +
      (∑ y, (outputMass B p (integerTable J) y : ℝ) * centeredPotential (posterior B p (integerTable J) y)) -
      centeredPotential p ≤ baselineRate - epsilon^5 := by
  have h := incorrect_integer_strictGap_posterior hB hp hfloor J hne
  rw [baselineC_eq_baselineRate, basePotential_eq_centered p hp] at h
  have he (y : Output) := basePotential_eq_centered _ (posterior_isBelief hB hp (integerTable J) y)
  simp only [he, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_cast_outputMass hp, one_mul] at h
  change outputDivergence B p (integerTable J) + _ - _ < _ at h
  linarith only [h]

theorem mixed_centered_loss {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s) (f : InputTable)
    {a b : State × State} (hab : inputType (f a.1 a.2) ≠ inputType (f b.1 b.2)) :
    outputDivergence B p f +
      (∑ y, (outputMass B p f y : ℝ) * centeredPotential (posterior B p f y)) -
      centeredPotential p ≤ baselineRate - epsilon^5 := by
  have h := (mixed_oneUse_bounds hB hp hfloor f hab).2
  have he (v : Belief) :
      max (potentialF 0) (potentialF (mean v)) = centeredPotential v + potentialF 0 := by
    unfold centeredPotential
    ring
  simp only [he, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_cast_outputMass hp, one_mul] at h
  change outputDivergence B p f + _ - _ ≤ _ at h
  have heps : epsilon^5 ≤ 1 / 2^18 := by norm_num [epsilon]
  linarith only [h, heps, baselineRate_ge_F0]

theorem deterministic_augmented_bound {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s)
    (hNo : ∀ w : Word, 0 ≤ applyWord B w resetVector 9) (f : InputTable) :
    outputDivergence B p f +
      (∑ y, (outputMass B p f y : ℝ) * augmentedPotential B (posterior B p f y)) -
      augmentedPotential B p ≤ baselineRate := by
  rcases inputTable_cases f with ⟨b, rfl⟩ | ⟨J, hJ⟩ | ⟨a, b, hm⟩
  · exact baseline_augmented_bound hB hp b
  · have hf : f = integerTable J := funext fun s => funext fun t => hJ s t
    subst f
    by_cases hn : ∃ s t, J s t ≠ t
    · apply adjusted_augmented_le_of_centered_loss hB hp
      exact integer_centered_loss hB hp hfloor J hn
    · push_neg at hn
      have he : integerTable J = honest := by funext s t; simp [integerTable, honest, hn]
      rw [he]
      exact honest_augmented_bound hB hp hNo
  · apply adjusted_augmented_le_of_centered_loss hB hp
    exact mixed_centered_loss hB hp hfloor f hm

end FeedbackGain
