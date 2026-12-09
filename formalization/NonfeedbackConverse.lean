import OperationalGenie
import OperationalRational
import NonfeedbackPosteriorBound
import OneUseBounds
import MixedBounds
import FeedbackAchievabilityEntropy
import Mathlib.Analysis.Convex.StdSimplex

/-! The capacity converse without feedback for the constructed channel. The
channel-specific estimates use bits. The operational coding model uses nats. -/

noncomputable section

namespace FeedbackGain

open Operational Achievability
open scoped BigOperators

def referenceOutput : Distribution Output :=
  ⟨realQ, fun y => (realQ_pos y).le, realQ_sum⟩

def baselineNats : ℝ := Real.log 2 * baselineRate

theorem log_two_mul_relEntropy {Y : Type*} [Fintype Y] (p q : Y → ℝ) :
    Real.log 2 * relEntropy p q = finiteKL p q := by
  unfold relEntropy finiteKL
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [h]

theorem baselineC_eq_baselineRate : baselineC = baselineRate := by
  have hm : (highMean : ℝ) = 58 * epsilon^2 := by
    norm_num [highMean, eps, epsilon]
  rw [baselineRate, hm]
  unfold baselineC
  ring

theorem baselineNats_nonneg : 0 ≤ baselineNats := by
  rw [baselineNats, ← baseline_divergence (B := fun _ => 0) uniform_isBelief false,
    outputDivergence, log_two_mul_relEntropy]
  exact finiteKL_nonneg _ _
    (fun y => by exact_mod_cast (outputMass_pos
      (B := fun _ => 0) ⟨by intro _ _ _; norm_num [eps], by simp, by simp, by simp, by simp⟩
        uniform_isBelief (baseline false) y).le)
    (by exact_mod_cast sum_outputMass (B := fun _ => 0) uniform_isBelief (baseline false))
    realQ_pos realQ_sum

def nonfeedbackPotential (p : State → ℝ) : ℝ := Real.log 2 * potentialF (currentMean p)

theorem nonfeedbackPotential_convex : ConvexOn ℝ (beliefDomain State) nonfeedbackPotential := by
  let m : (State → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := currentMean
      map_add' := fun u v => by
        simp [currentMean, weightedMean, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        simp [currentMean, weightedMean, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hsub : beliefDomain State ⊆ m ⁻¹' meanInterval :=
    fun _ hp => currentMean_mem _ hp.1 hp.2
  have hsimplex : Convex ℝ (beliefDomain State) := convex_stdSimplex ℝ State
  have hF := (potentialF_convex.comp_linearMap m).subset hsub hsimplex
  refine ⟨hsimplex, ?_⟩
  intro u hu v hv a b ha hb hab
  have hc := mul_le_mul_of_nonneg_left (hF.2 hu hv ha hb hab)
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  simp only [Function.comp_apply, smul_eq_mul] at hc
  change Real.log 2 * potentialF (m (a • u + b • v)) ≤
    a * (Real.log 2 * potentialF (m u)) + b * (Real.log 2 * potentialF (m v))
  linear_combination hc

private theorem cast_mean (p : Belief) : currentMean (fun s => (p s : ℝ)) = (mean p : ℝ) := by
  simp only [currentMean, weightedMean, label, mean, Rat.cast_sum, Rat.cast_mul, mul_comm]

private theorem joint_point (B : Matrices) (f : InputTable) (s : State) (y : Output) (t : State) :
    joint B (pointBelief s) f y t = transition B (f s t) s y / 21 := by
  simp [joint, pointBelief, ite_mul]

private theorem sum_point_output (B : Matrices) (p : Belief) (f : InputTable) (y : Output) :
    ∑ s : State, p s * outputMass B (pointBelief s) f y = outputMass B p f y := by
  simp only [outputMass, joint_point, Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm]
  simp only [joint, Finset.sum_div]

private theorem integerOut_eq_table (B : Matrices) (p : Belief) (J : Table) (y : Output) :
    integerOut B (fun s => (p s : ℝ)) J y =
      (outputMass B p (fun s t => .inr (J s t)) y : ℝ) := by
  calc
    _ = ∑ st : State × State,
        (p st.1 : ℝ) * (transition B (.inr (J st.1 st.2)) st.1 y : ℝ) / 21 := by
      unfold integerOut tableMean weightedMean tableWeight
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro st _
      rw [← cellRatio_transition B J y st]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [outputMass, joint, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        Finset.sum_div]

def rationalGenieBelief (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (h : Word State n) (y : Word Output n) : Belief :=
  fun s => (rationalChannel B hB).prefixJoint P (Fin.snoc h s) y /
    ∑ t : State, (rationalChannel B hB).prefixJoint P (Fin.snoc h t) y

theorem rationalGenieBelief_cast (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (h : Word State n) (y : Word Output n) (s : State) :
    (rationalGenieBelief B hB P h y s : ℝ) = genieBelief (operationalChannel B hB) P h y s := by
  simp only [rationalGenieBelief, Rat.cast_div, Rat.cast_sum, RationalStateChannel.cast_prefixJoint,
    genieBelief, geniePrefixMass, operationalChannel]

theorem rationalGenieBelief_isBelief (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (h : Word State n) (y : Word Output n) :
    IsBelief (rationalGenieBelief B hB P h y) := by
  constructor
  · intro s
    have hh := genieBelief_nonneg (operationalChannel B hB) P h y s
    rw [← rationalGenieBelief_cast] at hh
    exact_mod_cast hh
  · have hh := genieBelief_sum (operationalChannel B hB) (operationalChannel_fullSupport B hB)
      (operationalChannel_prior_pos B hB) P h y
    simp_rw [← rationalGenieBelief_cast] at hh
    exact_mod_cast hh

theorem rationalGenieBelief_floor (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (h : Word State n) (y : Word Output n) (s : State) :
    1 / 126 ≤ rationalGenieBelief B hB P h y s := by
  have hr (x : Input) (s : State) (z : Output) :
      (1/3 : ℝ) * realQ z ≤ ((operationalChannel B hB).row x s).prob z ∧
        ((operationalChannel B hB).row x s).prob z ≤ 2 * realQ z := by
    have ht := transition_bounds B hB.small x s z
    change (1/3 : ℝ) * (Q z : ℝ) ≤ (transition B x s z : ℝ) ∧
      (transition B x s z : ℝ) ≤ 2 * (Q z : ℝ)
    rw [show (1/3 : ℝ) * (Q z : ℝ) = (Q z : ℝ) / 3 by ring]
    exact_mod_cast ht
  have H := genieBelief_floor_of_row_bounds (operationalChannel B hB)
    (operationalChannel_fullSupport B hB) (operationalChannel_prior_pos B hB)
    realQ (a := 1/3) (b := 2) (by norm_num) (by norm_num) hr P h y s
  change (1/3 : ℝ) / 2 * (uniformState s : ℝ) ≤ _ at H
  rw [← rationalGenieBelief_cast] at H
  norm_num [uniformState] at H
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  exact H

def genieTable {n : ℕ} (P : Policy State Input Output (n+1))
    (h : Word State n) (y : Word Output n) : InputTable :=
  fun s t => P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y

theorem genieTable_noFeedback {n : ℕ} (P : Policy State Input Output (n+1))
    (hP : P.noFeedback) (h : Word State n) (y z : Word Output n) :
    genieTable P h y = genieTable P h z := by
  funext s t
  exact hP _ _ _ _

theorem genieTransition_eq_table (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (h : Word State n) (y : Word Output n)
    (s : State) (z : Output) :
    genieTransition (operationalChannel B hB) P h y s z =
      (outputMass B (pointBelief s) (genieTable P h y) z : ℝ) := by
  change (∑ t : State, (uniformState t : ℝ) * (transition B (genieTable P h y s t) s z : ℝ)) = _
  simp only [outputMass, joint_point, uniformState, Rat.cast_sum, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem genieNextProb_eq_table (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (h : Word State n) (y : Word Output n)
    (z : Output) :
    genieNextProb (operationalChannel B hB) P h y z =
      (outputMass B (rationalGenieBelief B hB P.dropLast h y) (genieTable P h y) z : ℝ) := by
  unfold genieNextProb
  simp_rw [← rationalGenieBelief_cast, genieTransition_eq_table]
  exact_mod_cast sum_point_output B (rationalGenieBelief B hB P.dropLast h y) (genieTable P h y) z

theorem genieBelief_snoc_eq_table (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (h : Word State n) (y : Word Output n)
    (s : State) (z : Output) :
    genieBelief (operationalChannel B hB) P (Fin.snoc h s) (Fin.snoc y z) =
      fun t => (posterior B (pointBelief s) (genieTable P h y) z t : ℝ) := by
  funext t
  rw [genieBelief_snoc _ (operationalChannel_fullSupport B hB) (operationalChannel_prior_pos B hB),
    genieTransition_eq_table]
  change (uniformState t : ℝ) * (transition B (genieTable P h y s t) s z : ℝ) /
    (outputMass B (pointBelief s) (genieTable P h y) z : ℝ) = _
  simp only [posterior, joint_point, uniformState, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

def pointExpectedF (B : Matrices) (f : InputTable) (s : State) : ℝ :=
  ∑ z : Output, (outputMass B (pointBelief s) f z : ℝ) *
    potentialF (mean (posterior B (pointBelief s) f z) : ℝ)

private theorem genieNextPotential_eq_table (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output (n+1)) (h : Word State n) (y : Word Output n) :
    genieNextPotential (operationalChannel B hB) P nonfeedbackPotential h y =
      Real.log 2 * ∑ s : State, (rationalGenieBelief B hB P.dropLast h y s : ℝ) *
        pointExpectedF B (genieTable P h y) s := by
  unfold genieNextPotential nonfeedbackPotential pointExpectedF
  simp_rw [← rationalGenieBelief_cast, genieTransition_eq_table, genieBelief_snoc_eq_table, cast_mean,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem genieCurrentPotential_eq_table (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (P : Policy State Input Output n) (h : Word State n) (y : Word Output n) :
    nonfeedbackPotential (genieBelief (operationalChannel B hB) P h y) =
      Real.log 2 * potentialF (mean (rationalGenieBelief B hB P h y) : ℝ) := by
  unfold nonfeedbackPotential
  rw [show genieBelief (operationalChannel B hB) P h y =
    fun s => (rationalGenieBelief B hB P h y s : ℝ) from funext fun s =>
      (rationalGenieBelief_cast B hB P h y s).symm, cast_mean]

private theorem outputMass_cast_norm (B : Matrices) (p : Belief) (hp : IsBelief p)
    (f : InputTable) : ∑ y, (outputMass B p f y : ℝ) = 1 := by
  exact_mod_cast sum_outputMass (B := B) hp f

private theorem average_point_bound {B : Matrices} {p : Belief} (hp : IsBelief p)
    (f : InputTable) (d : ℝ) (h : ∀ s, pointExpectedF B f s ≤ d) :
    ∑ s, (p s : ℝ) * pointExpectedF B f s ≤ d := by
  calc
    _ ≤ ∑ s, (p s : ℝ) * d := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (h s) (by exact_mod_cast hp.nonneg s)
    _ = _ := by
      have hs : ∑ s, (p s : ℝ) = 1 := by exact_mod_cast hp.mass
      rw [← Finset.sum_mul, hs, one_mul]

private theorem baseF_le_baselineRate : potentialF 0 ≤ baselineRate := by
  have h := potentialF_strictMono.monotoneOn zero_mem_interval highMean_mem_interval highMean_nonneg
  unfold baselineRate
  linarith

private theorem nf_potential_range {p : Belief} (hp : IsBelief p) :
    |potentialF (mean p : ℝ) - potentialF 0| ≤ 7 * epsilon := by
  have hmean := mean_mem_interval hp
  have h := potentialF_lipschitz zero_mem_interval hmean
  rw [sub_zero] at h
  exact h.trans (by
    have habs : |(mean p : ℝ)| ≤ 14 := abs_le.mpr hmean
    have hm := mul_le_mul_of_nonneg_left habs
      (show 0 ≤ epsilon / 2 by exact div_nonneg epsilon_pos.le (by norm_num))
    linarith)

private theorem nf_mixed_table_bound {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s)
    (f : InputTable) {a b : State × State}
    (hab : inputType (f a.1 a.2) ≠ inputType (f b.1 b.2)) :
    outputDivergence B p f + (∑ s, (p s : ℝ) * pointExpectedF B f s) -
      potentialF (mean p : ℝ) ≤ baselineRate := by
  have hd := (mixed_oneUse_bounds hB hp hfloor f hab).1
  have he := average_point_bound hp f (potentialF 0 + 7 * epsilon) (fun s => by
    let hp' := pointBelief_isBelief s
    unfold pointExpectedF
    calc
      _ ≤ ∑ y : Output, (outputMass B (pointBelief s) f y : ℝ) * (potentialF 0 + 7 * epsilon) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (by have h := (abs_le.mp (nf_potential_range (posterior_isBelief hB hp' f y))).2
              linarith)
          (by exact_mod_cast (outputMass_pos hB hp' f y).le)
      _ = _ := by rw [← Finset.sum_mul, outputMass_cast_norm B _ hp', one_mul])
  have hlo := (abs_le.mp (nf_potential_range hp)).1
  have hn : 14 * epsilon ≤ 1 / 2^18 := by norm_num [epsilon]
  unfold outputDivergence
  linarith only [hd, he, hlo, hn, baseF_le_baselineRate]

set_option maxRecDepth 6000 in
private theorem nf_integer_table_bound {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (J : Table) :
    outputDivergence B p (fun s t => .inr (J s t)) +
      (∑ s, (p s : ℝ) * pointExpectedF B (fun s t => .inr (J s t)) s) -
      potentialF (mean p : ℝ) ≤ baselineRate := by
  have he := average_point_bound hp (fun s t => .inr (J s t))
    (potentialF 0 + 2^22 * epsilon^6) (fun s => fixed_integer_expected_F_bound hB J s)
  have hd := integer_nonfeedback_slack B hB.small (fun s => (p s : ℝ))
    (fun s => by change 0 ≤ (p s : ℝ); exact_mod_cast hp.nonneg s)
    (by change (∑ s, (p s : ℝ)) = 1; exact_mod_cast hp.mass) J
  rw [show integerOut B (fun s => (p s : ℝ)) J =
    fun y => (outputMass B p (fun s t => .inr (J s t)) y : ℝ) from
    funext (integerOut_eq_table B p J), cast_mean, baselineC_eq_baselineRate] at hd
  unfold realQ at hd
  unfold outputDivergence
  linarith only [hd, he]

private theorem nf_baseline_pointExpectedF {B : Matrices} (hB : MatrixConditions B)
    (b : Bool) (s : State) :
    pointExpectedF B (baseline b) s = potentialF 0 := by
  unfold pointExpectedF
  simp only [baseline_posterior hB (pointBelief_isBelief s), mean_uniform, Rat.cast_zero,
    ← Finset.sum_mul, outputMass_cast_norm B _ (pointBelief_isBelief s), one_mul]

private theorem nf_prior_potential (B : Matrices) (hB : MatrixConditions B) :
    nonfeedbackPotential (operationalChannel B hB).prior.prob = Real.log 2 * potentialF 0 := by
  change Real.log 2 * potentialF (currentMean (fun s => (uniformState s : ℝ))) = _
  simp [cast_mean, mean_uniform]

private theorem nf_genie_history_cases (B : Matrices) (hB : MatrixConditions B)
    {n : ℕ} (P : Policy State Input Output (n+1)) (hP : P.noFeedback) (h : Word State n) :
    (∀ y : Word Output n,
      finiteKL (genieNextProb (operationalChannel B hB) P h y) referenceOutput.prob +
        genieNextPotential (operationalChannel B hB) P nonfeedbackPotential h y -
        nonfeedbackPotential (genieBelief (operationalChannel B hB) P.dropLast h y) ≤ baselineNats) ∨
    (∀ y : Word Output n,
      finiteKL (genieNextProb (operationalChannel B hB) P h y) referenceOutput.prob = baselineNats ∧
        genieNextPotential (operationalChannel B hB) P nonfeedbackPotential h y =
          nonfeedbackPotential (operationalChannel B hB).prior.prob) := by
  let y0 : Word Output n := fun _ => 0
  let f := genieTable P h y0
  have hf (y : Word Output n) : genieTable P h y = f := genieTable_noFeedback P hP h y y0
  have hd (y : Word Output n) : finiteKL (genieNextProb (operationalChannel B hB) P h y)
      referenceOutput.prob = Real.log 2 * outputDivergence B (rationalGenieBelief B hB P.dropLast h y) f := by
    rw [show genieNextProb (operationalChannel B hB) P h y =
      fun z => (outputMass B (rationalGenieBelief B hB P.dropLast h y) (genieTable P h y) z : ℝ)
      from funext (genieNextProb_eq_table B hB P h y), hf y, outputDivergence, log_two_mul_relEntropy]
    rfl
  have he (y : Word Output n) : genieNextPotential (operationalChannel B hB) P nonfeedbackPotential h y =
      Real.log 2 * ∑ s, (rationalGenieBelief B hB P.dropLast h y s : ℝ) * pointExpectedF B f s := by
    rw [genieNextPotential_eq_table, hf]
  have hr (hy : ∀ y : Word Output n,
      outputDivergence B (rationalGenieBelief B hB P.dropLast h y) f +
        (∑ s, (rationalGenieBelief B hB P.dropLast h y s : ℝ) * pointExpectedF B f s) -
        potentialF (mean (rationalGenieBelief B hB P.dropLast h y) : ℝ) ≤ baselineRate) :
      ∀ y : Word Output n,
      finiteKL (genieNextProb (operationalChannel B hB) P h y) referenceOutput.prob +
        genieNextPotential (operationalChannel B hB) P nonfeedbackPotential h y -
        nonfeedbackPotential (genieBelief (operationalChannel B hB) P.dropLast h y) ≤ baselineNats := by
    intro y
    rw [hd y, he y, genieCurrentPotential_eq_table, baselineNats, ← mul_add, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hy y) (Real.log_pos (by norm_num)).le
  rcases inputTable_cases f with ⟨b, hb⟩ | ⟨J, hJ⟩ | ⟨a, b, hab⟩
  · right
    intro y
    have hp := rationalGenieBelief_isBelief B hB P.dropLast h y
    have hs : ∑ s, (rationalGenieBelief B hB P.dropLast h y s : ℝ) = 1 := by exact_mod_cast hp.mass
    constructor
    · rw [hd y, hb, baseline_divergence hp, baselineNats]
    · rw [he y, hb, nf_prior_potential]
      simp only [nf_baseline_pointExpectedF hB, ← Finset.sum_mul, hs, one_mul]
  · left
    apply hr
    intro y
    rw [show f = fun s t => .inr (J s t) from funext fun s => funext (hJ s)]
    exact nf_integer_table_bound hB (rationalGenieBelief_isBelief B hB P.dropLast h y) J
  · left
    apply hr
    intro y
    exact nf_mixed_table_bound hB (rationalGenieBelief_isBelief B hB P.dropLast h y)
      (rationalGenieBelief_floor B hB P.dropLast h y) f hab

theorem nonfeedback_capacity_le (B : Matrices) (hB : MatrixConditions B) :
    capacity (operationalChannel B hB) false ≤ baselineNats := by
  apply capacity_nonfeedback_le_of_geniePotential (operationalChannel B hB)
    (operationalChannel_fullSupport B hB) (operationalChannel_prior_pos B hB)
    referenceOutput realQ_pos nonfeedbackPotential nonfeedbackPotential_convex
    baselineNats baselineNats_nonneg
  intro n P hP
  exact genieStepBound_of_by_history (operationalChannel B hB)
    (operationalChannel_fullSupport B hB) (operationalChannel_prior_pos B hB) referenceOutput
    nonfeedbackPotential nonfeedbackPotential_convex baselineNats P
    (nf_genie_history_cases B hB P hP)

end FeedbackGain
