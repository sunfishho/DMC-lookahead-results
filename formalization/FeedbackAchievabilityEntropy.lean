import HonestMeans
import BoundsAnalysis
import BoundsKL
import OperationalKL

/-! Exact one-use divergences and the potential for the honest input policy. -/

namespace FeedbackGain.Achievability

open Finset
open scoped BigOperators

set_option maxRecDepth 2048

theorem cast_eps : (eps : ℝ) = epsilon := by norm_num [eps, epsilon]

theorem mean_mem_interval {p : Belief} (hp : IsBelief p) : (mean p : ℝ) ∈ meanInterval := by
  have hl (s : State) := (abs_le.mp (stateLabel_abs_le s)).1
  have hr (s : State) := (abs_le.mp (stateLabel_abs_le s)).2
  have hL : (∑ s, (-13 : ℚ) * p s) ≤ mean p := by
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hl s) (hp.nonneg s)
  have hR : mean p ≤ ∑ s, (13 : ℚ) * p s := by
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hr s) (hp.nonneg s)
  simp only [← mul_sum, hp.mass, mul_one] at hL hR
  have hL' : (-13 : ℝ) ≤ (mean p : ℝ) := by exact_mod_cast hL
  have hR' : (mean p : ℝ) ≤ (13 : ℝ) := by exact_mod_cast hR
  exact ⟨by linarith, by linarith⟩

theorem highMean_mem_interval : (highMean : ℝ) ∈ meanInterval := by
  constructor <;> norm_num [highMean, eps]

theorem highMean_nonneg : (0 : ℝ) ≤ (highMean : ℝ) := by
  norm_num [highMean, eps]

theorem zero_mem_interval : (0 : ℝ) ∈ meanInterval := by
  constructor <;> norm_num

noncomputable def centeredPotential (p : Belief) : ℝ :=
  max (potentialF 0) (potentialF (mean p)) - potentialF 0

theorem centeredPotential_nonneg (p : Belief) : 0 ≤ centeredPotential p :=
  sub_nonneg.mpr (le_max_left _ _)

theorem centeredPotential_of_nonpos {p : Belief} (hp : IsBelief p) (h : mean p ≤ 0) :
    centeredPotential p = 0 := by
  have h' : (mean p : ℝ) ≤ 0 := by exact_mod_cast h
  simp only [centeredPotential,
    max_eq_left (potentialF_strictMono.monotoneOn (mean_mem_interval hp) zero_mem_interval h'),
    sub_self]

theorem centeredPotential_of_nonneg {p : Belief} (hp : IsBelief p) (h : 0 ≤ mean p) :
    centeredPotential p = potentialF (mean p) - potentialF 0 := by
  have h' : 0 ≤ (mean p : ℝ) := by exact_mod_cast h
  exact congrArg (fun r => r - potentialF 0)
    (max_eq_right (potentialF_strictMono.monotoneOn zero_mem_interval (mean_mem_interval hp) h'))

theorem centeredPotential_pos_iff {p : Belief} (hp : IsBelief p) :
    0 < centeredPotential p ↔ 0 < mean p := by
  constructor
  · intro h
    by_contra! le
    rw [centeredPotential_of_nonpos hp le] at h
    exact lt_irrefl _ h
  · intro h
    rw [centeredPotential_of_nonneg hp h.le]
    apply sub_pos.mpr
    exact potentialF_strictMono zero_mem_interval (mean_mem_interval hp) (by exact_mod_cast h)

theorem centeredPotential_le {p : Belief} (hp : IsBelief p) :
    centeredPotential p ≤ potentialF 14 - potentialF 0 := by
  have h14 : (14 : ℝ) ∈ meanInterval := by constructor <;> norm_num
  apply sub_le_sub_right
  apply max_le
  · exact potentialF_strictMono.monotoneOn zero_mem_interval h14 (by norm_num)
  · exact potentialF_strictMono.monotoneOn (mean_mem_interval hp) h14 (mean_mem_interval hp).2

private noncomputable def term (a b : ℝ) : ℝ := a * Real.log (a/b) / Real.log 2

@[simp] private theorem term_self (a : ℝ) (ha : a ≠ 0) : term a a = 0 := by
  simp [term, ha]

private theorem relEntropy_six (p q : Output → ℝ) :
    relEntropy p q = term (p 0) (q 0) + (term (p 1) (q 1) +
      (term (p 2) (q 2) + (term (p 3) (q 3) + (term (p 4) (q 4) + term (p 5) (q 5))))) := by
  simp only [relEntropy, term, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private noncomputable def pair (q u : ℝ) : ℝ :=
  term (q*(3/2+epsilon*u)) q + term (q*(1/2-epsilon*u)) q

private theorem pair_eq (q u : ℝ) (hq : 0 < q) (hu : u ∈ meanInterval) :
    pair q u = 4*q*potentialF u := by
  have hb := bias_bounds hu
  have h₁ : 0 < bias u := by linarith [hb.1]
  have h₂ : 0 < 1 - bias u := by linarith [hb.2]
  have hb1 : (3/2 + epsilon*u) = 2 * bias u := by unfold bias; ring
  have hb2 : (1/2 - epsilon*u) = 2 * (1-bias u) := by unfold bias; ring
  unfold pair term
  rw [hb1, hb2, mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hq.ne']
  rw [Real.log_mul (by norm_num) h₁.ne', Real.log_mul (by norm_num) h₂.ne']
  unfold potentialF Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
  ring

noncomputable def outputDivergence (B : Matrices) (p : Belief) (f : InputTable) : ℝ :=
  relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ))

theorem finiteKL_eq_log_two_mul_relEntropy {Y : Type*} [Fintype Y] (p q : Y → ℝ) :
    Operational.finiteKL p q = Real.log 2 * relEntropy p q := by
  unfold Operational.finiteKL relEntropy
  rw [← Finset.sum_div, mul_comm (Real.log 2),
    div_mul_cancel₀ _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']

theorem honest_divergence {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) : outputDivergence B p honest = potentialF (mean p) := by
  have h0 := honest_matrix_outputMass hB hp 0
  have h1 := honest_matrix_outputMass hB hp 1
  change outputMass B p honest 0 = Q 0 at h0
  change outputMass B p honest 1 = Q 1 at h1
  unfold outputDivergence
  rw [relEntropy_six]
  simp only [h0, h1, (honest_last_outputMass hB hp).1, (honest_last_outputMass hB hp).2,
    honest_readout_outputMass hp, honest_four_outputMass hp,
    term_self _ (Rat.cast_ne_zero.mpr (Q_pos _).ne'), add_zero, zero_add]
  push_cast
  rw [cast_eps]
  have hq2 : (Q 2 : ℝ) = 1/4 := by
    change (((1/4 : ℚ)) : ℝ) = 1/4
    norm_num
  have hq3 : (Q 3 : ℝ) = 1/4 := hq2
  rw [hq2, hq3]
  have he : pair (1/4) (mean p) = potentialF (mean p) := by
    rw [pair_eq (1/4) _ (by norm_num) (mean_mem_interval hp)]
    ring
  unfold pair at he
  rw [show (3/2 + epsilon * (mean p : ℝ))/4 = 1/4*(3/2+epsilon*(mean p : ℝ)) by ring,
    show (1/2 - epsilon * (mean p : ℝ))/4 = 1/4*(1/2-epsilon*(mean p : ℝ)) by ring]
  exact he

noncomputable def baselineRate : ℝ :=
  (3/4) * potentialF 0 + (1/4) * potentialF (highMean : ℝ)

theorem baseline_divergence {B : Matrices} {p : Belief} (hp : IsBelief p) (b : Bool) :
    outputDivergence B p (baseline b) = baselineRate := by
  have hi : epsilon * (highMean : ℝ) = 58 * epsilon^3 := by
    unfold highMean
    push_cast
    rw [cast_eps]
    ring
  have hp0 := pair_eq (3/16) 0 (by norm_num) zero_mem_interval
  have hph := pair_eq (1/16) (highMean : ℝ) (by norm_num) highMean_mem_interval
  have hq (y : Output) : (Q y : ℝ) = ![1/16,3/16,1/4,1/4,1/16,3/16] y := by
    fin_cases y <;> simp [Q]
  have hcast (s : ℚ) (y : Output) : (baselineRatios s y : ℝ) =
      ![1+(s:ℝ)*(1/2+58*epsilon^3), 1+(s:ℝ)/2, 1, 1,
        1-(s:ℝ)*(1/2+58*epsilon^3), 1-(s:ℝ)/2] y := by
    fin_cases y <;> simp [baselineRatios, cast_eps]
  unfold outputDivergence
  rw [relEntropy_six]
  simp only [baseline_outputMass B hp, Rat.cast_mul, hq, hcast]
  calc
    _ = pair (3/16) 0 + pair (1/16) (highMean : ℝ) := by
      unfold pair
      rw [hi]
      generalize epsilon = e
      have ht : term (1/4) (1/4) = 0 := term_self _ (by norm_num)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
        change
          term (1/16*(1 + (-1)*(1/2+58*e^3))) (1/16) +
          (term (3/16*(1 + (-1)/2)) (3/16) +
            (term (1/4*1) (1/4) + (term (1/4*1) (1/4) +
              (term (1/16*(1 - (-1)*(1/2+58*e^3))) (1/16) +
                term (3/16*(1 - (-1)/2)) (3/16))))) = _
        simp only [mul_one, ht, zero_add]
        ring_nf
      · simp only [↓reduceIte, Rat.cast_one]
        change
          term (1/16*(1 + 1*(1/2+58*e^3))) (1/16) +
          (term (3/16*(1 + 1/2)) (3/16) +
            (term (1/4*1) (1/4) + (term (1/4*1) (1/4) +
              (term (1/16*(1 - 1*(1/2+58*e^3))) (1/16) +
                term (3/16*(1 - 1/2)) (3/16))))) = _
        simp only [mul_one, ht, zero_add]
        ring_nf
    _ = baselineRate := by rw [hp0, hph]; unfold baselineRate; ring

theorem baseline_divergence_nats {B : Matrices} {p : Belief} (hp : IsBelief p) (b : Bool) :
    Operational.finiteKL (fun y => (outputMass B p (baseline b) y : ℝ)) (fun y => (Q y : ℝ)) =
      Real.log 2 * baselineRate := by
  rw [finiteKL_eq_log_two_mul_relEntropy]
  exact congrArg (Real.log 2 * ·) (baseline_divergence hp b)

/-- The extra expected potential from the third output. -/
noncomputable def gain (B : Matrices) (p : Belief) : ℝ :=
  (outputMass B p honest 2 : ℝ) * centeredPotential (posterior B p honest 2)

theorem gain_nonneg {B : Matrices} (hB : MatrixConditions B) {p : Belief} (hp : IsBelief p) :
    0 ≤ gain B p :=
  mul_nonneg (by exact_mod_cast (outputMass_pos hB hp honest 2).le) (centeredPotential_nonneg _)

theorem gain_pos_iff {B : Matrices} (hB : MatrixConditions B) {p : Belief} (hp : IsBelief p) :
    0 < gain B p ↔ p 9 < 1/21 := by
  have hP : (0 : ℝ) < (outputMass B p honest 2 : ℝ) := by
    exact_mod_cast outputMass_pos hB hp honest 2
  rw [gain, mul_pos_iff_of_pos_left hP, centeredPotential_pos_iff (posterior_isBelief hB hp honest 2),
    honest_three_mean_pos_iff hB hp]

theorem gain_bound {B : Matrices} (hB : MatrixConditions B) {p : Belief} (hp : IsBelief p) :
    gain B p ≤ (58/8 : ℝ) * epsilon^5 * max 0 (1/21 - (p 9 : ℝ)) := by
  have he := epsilon_pos
  by_cases hμ : 0 < mean (posterior B p honest 2)
  · have hμr : (0 : ℝ) < (mean (posterior B p honest 2) : ℝ) := by exact_mod_cast hμ
    have hpr := posterior_isBelief hB hp honest 2
    have hP : (0 : ℝ) < (outputMass B p honest 2 : ℝ) := by
      exact_mod_cast outputMass_pos hB hp honest 2
    have hA := potentialF_lipschitz zero_mem_interval (mean_mem_interval hpr)
    rw [sub_zero, abs_of_nonneg hμr.le] at hA
    have hC : centeredPotential (posterior B p honest 2) ≤
        (epsilon / 2) * (mean (posterior B p honest 2) : ℝ) := by
      rw [centeredPotential_of_nonneg hpr hμ.le]
      exact (le_abs_self _).trans hA
    have hW :
        (outputMass B p honest 2 : ℝ) * (mean (posterior B p honest 2) : ℝ) =
          58 * epsilon^4 * (1/21 - (p 9 : ℝ))/4 := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) (honest_three_weighted_mean hB hp)
      push_cast at h
      simpa only [cast_eps] using h
    calc
      gain B p ≤ (outputMass B p honest 2 : ℝ) *
          ((epsilon/2) * (mean (posterior B p honest 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hC hP.le
      _ = (58/8 : ℝ) * epsilon^5 * (1/21 - (p 9 : ℝ)) := by
        rw [mul_left_comm, hW]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · rw [gain, centeredPotential_of_nonpos (posterior_isBelief hB hp honest 2) (le_of_not_gt hμ),
      mul_zero]
    exact mul_nonneg (by positivity) (le_max_left _ _)

theorem honest_centered_expectation {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) :
    (∑ y, (outputMass B p honest y : ℝ) * centeredPotential (posterior B p honest y)) =
      baselineRate - potentialF 0 + gain B p := by
  have hhigh : 0 ≤ highMean := by exact_mod_cast highMean_nonneg
  have hmatrix (i : Fin 2) :
      centeredPotential (posterior B p honest (matrixOutput i)) =
        potentialF (highMean : ℝ) - potentialF 0 := by
    have he := honest_matrix_mean hB hp i
    have hn : 0 ≤ mean (posterior B p honest (matrixOutput i)) := by rw [he]; exact hhigh
    rw [centeredPotential_of_nonneg (posterior_isBelief hB hp honest _) hn, he]
  have hs0 := hmatrix 0
  have hs1 := hmatrix 1
  change centeredPotential (posterior B p honest 0) = _ at hs0
  change centeredPotential (posterior B p honest 1) = _ at hs1
  have hp0 := honest_matrix_outputMass hB hp 0
  have hp1 := honest_matrix_outputMass hB hp 1
  change outputMass B p honest 0 = 1/16 at hp0
  change outputMass B p honest 1 = 3/16 at hp1
  have hz3 := centeredPotential_of_nonpos (posterior_isBelief hB hp honest 3)
    (honest_four_mean_neg hB hp).le
  have hz4 := centeredPotential_of_nonpos (posterior_isBelief hB hp honest 4)
    (honest_last_mean_neg hB hp).1.le
  have hz5 := centeredPotential_of_nonpos (posterior_isBelief hB hp honest 5)
    (honest_last_mean_neg hB hp).2.le
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (outputMass B p honest 0 : ℝ) * centeredPotential (posterior B p honest 0) +
      ((outputMass B p honest 1 : ℝ) * centeredPotential (posterior B p honest 1) +
        (gain B p + ((outputMass B p honest 3 : ℝ) * centeredPotential (posterior B p honest 3) +
          ((outputMass B p honest 4 : ℝ) * centeredPotential (posterior B p honest 4) +
            (outputMass B p honest 5 : ℝ) * centeredPotential (posterior B p honest 5))))) =
      baselineRate - potentialF 0 + gain B p
  rw [hp0, hp1, hs0, hs1, hz3, hz4, hz5]
  norm_num [baselineRate]
  ring

theorem honest_adjusted_gain {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (hu : 0 ≤ mean p) :
    outputDivergence B p honest +
      (∑ y, (outputMass B p honest y : ℝ) * centeredPotential (posterior B p honest y)) -
        centeredPotential p - baselineRate = gain B p := by
  rw [honest_divergence hB hp, honest_centered_expectation hB hp,
    centeredPotential_of_nonneg hp hu]
  ring

end FeedbackGain.Achievability
