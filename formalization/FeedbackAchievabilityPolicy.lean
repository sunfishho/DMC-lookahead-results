import FeedbackAchievabilityEntropy
import FeedbackAchievabilityStop
import MatrixWords

/-! The selected matrix word gives a positive-excess path for the stopped
honest policy. -/

namespace FeedbackGain.Achievability

abbrev ValidBelief := {p : Belief // IsBelief p}

def initialBelief : ValidBelief := ⟨uniformState, uniform_isBelief⟩

noncomputable def honestProcess (B : Matrices) (hB : MatrixConditions B) :
    Process ValidBelief Output where
  probability p y := (outputMass B p.val honest y : ℝ)
  next p y := ⟨posterior B p.val honest y, posterior_isBelief hB p.property honest y⟩
  nonneg p y := by exact_mod_cast (outputMass_pos hB p.property honest y).le
  mass p := by exact_mod_cast sum_outputMass (B := B) p.property honest

def continueHonest (p : ValidBelief) : Prop := 0 ≤ mean p.val

instance : DecidablePred continueHonest := fun p =>
  inferInstanceAs (Decidable (0 ≤ mean p.val))

noncomputable def stoppedHonest (B : Matrices) (hB : MatrixConditions B) :
    Process (Option ValidBelief) Output :=
  stopped (honestProcess B hB) continueHonest
    (fun y => (outputMass B uniformState (baseline true) y : ℝ))
    (fun y => by
      change 0 ≤ (outputMass B uniformState (baseline true) y : ℝ)
      exact_mod_cast (outputMass_pos hB uniform_isBelief (baseline true) y).le)
    (by
      change (∑ y, (outputMass B uniformState (baseline true) y : ℝ)) = 1
      exact_mod_cast sum_outputMass (B := B) uniform_isBelief (baseline true))

theorem surviving_matrix_word (B : Matrices) (hB : MatrixConditions B)
    (p : ValidBelief) (hp : continueHonest p) (w : FeedbackGain.Word) :
    survives (honestProcess B hB) continueHonest p (w.map matrixOutput) := by
  induction w generalizing p with
  | nil => exact hp
  | cons i w ih =>
    refine ⟨hp, ih _ ?_⟩
    change 0 ≤ mean (posterior B p.val honest (matrixOutput i))
    rw [honest_matrix_mean hB p.property i]
    exact_mod_cast highMean_nonneg

theorem surviving_readout_word (B : Matrices) (hB : MatrixConditions B) (w : FeedbackGain.Word) :
    survives (honestProcess B hB) continueHonest initialBelief (2 :: w.map matrixOutput) := by
  refine ⟨le_of_eq mean_uniform.symm, surviving_matrix_word B hB _ ?_ w⟩
  change 0 ≤ mean (posterior B uniformState honest 2)
  have h := honest_three_weighted_mean hB uniform_isBelief
  have hP := outputMass_pos hB uniform_isBelief honest 2
  rw [show uniformState 9 = 1/21 from rfl, sub_self, mul_zero, zero_div] at h
  rw [(mul_eq_zero.mp h).resolve_left hP.ne']

theorem honest_path_weight_pos (B : Matrices) (hB : MatrixConditions B)
    (w : List Output) (p : ValidBelief) : 0 < (honestProcess B hB).weight p w := by
  induction w generalizing p with
  | nil => simp [Process.weight]
  | cons y w ih =>
    change 0 < (outputMass B p.val honest y : ℝ) * _
    exact mul_pos (by exact_mod_cast outputMass_pos hB p.property honest y) (ih _)

theorem honest_endpoint (B : Matrices) (hB : MatrixConditions B)
    (w : List Output) (p : ValidBelief) :
    ((honestProcess B hB).endpoint p w).val = followHonest B w p.val := by
  induction w generalizing p with
  | nil => rfl
  | cons y w ih => exact ih _

set_option maxRecDepth 2048 in
theorem stoppedHonest_above_baseline (B : Matrices) (hB : MatrixConditions B)
    (w : FeedbackGain.Word) (hw : applyWord B w resetVector 9 < 0) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * baselineRate <
      (stoppedHonest B hB).total
        (choose continueHonest (fun p => outputDivergence B p.val honest) baselineRate)
        n (some initialBelief) := by
  let H := honestProcess B hB
  let D := potentialF 14 - potentialF 0
  have hD : 0 ≤ D := by
    apply sub_nonneg.mpr
    exact potentialF_strictMono.monotoneOn zero_mem_interval ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hone (p : ValidBelief) (hp : continueHonest p) :
      outputDivergence B p.val honest +
        H.average (fun z => if continueHonest z then centeredPotential z.val else 0) p -
          centeredPotential p.val - baselineRate = gain B p.val := by
    have hc (z : ValidBelief) :
        (if continueHonest z then centeredPotential z.val else 0) = centeredPotential z.val := by
      by_cases h : continueHonest z
      · simp only [if_pos h]
      · exact (if_neg h).trans (centeredPotential_of_nonpos z.property (le_of_not_ge h)).symm
    simp_rw [hc]
    exact honest_adjusted_gain hB p.property hp
  have hinit : centeredPotential initialBelief.val = 0 :=
    centeredPotential_of_nonpos uniform_isBelief (le_of_eq mean_uniform)
  have hkill (p : ValidBelief) :
      ¬ continueHonest (H.next p 3) :=
    not_le.mpr (honest_four_mean_neg hB p.property)
  have hmass (p : ValidBelief) : 1 - (11/12 : ℝ) ≤ H.probability p 3 := by
    have h := (outputMass_bounds hB p.property honest 3).1
    rw [show Q 3 / 3 = (1/12 : ℚ) by change (1/4 : ℚ)/3 = _; norm_num] at h
    have hr : (1/12 : ℝ) ≤ H.probability p 3 := by
      change (1/12 : ℝ) ≤ (outputMass B p.val honest 3 : ℝ)
      have h' : ((1/12 : ℚ) : ℝ) ≤ (outputMass B p.val honest 3 : ℝ) := Rat.cast_le.mpr h
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h'
    linarith
  let ys := (2 : Output) :: w.map matrixOutput
  have hpos : 0 < gain B (H.endpoint initialBelief ys).val := by
    rw [gain_pos_iff hB (H.endpoint initialBelief ys).property, honest_endpoint]
    exact (passing_history_iff B hB w).2 hw
  exact stopped_profitable H continueHonest _ _ _ baselineRate D (11/12)
    (fun p => outputDivergence B p.val honest) (fun p => centeredPotential p.val)
    (fun p => gain B p.val) hone
    (fun p _ => centeredPotential_le p.property) (fun p _ => gain_nonneg hB p.property)
    3 (fun p _ => hkill p) (fun p _ => hmass p) hD (by norm_num) (by norm_num)
    initialBelief hinit ys (surviving_readout_word B hB w)
    (honest_path_weight_pos B hB ys _) hpos

end FeedbackGain.Achievability
