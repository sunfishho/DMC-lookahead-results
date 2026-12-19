import ZSNonfeedbackStep
import OperationalZeroSupport
import OperationalDelay

/-! The ZS converse without feedback and with delay at least two. After fixing
the older states and outputs, the same local bound applies to both models. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational

/-- With the state prefix and past outputs fixed, vary the next state. -/
private def lastRule {n : ℕ} (P : Policy Bool Bool Bool (n+1)) (h : Word Bool (n+1))
    (y : Word Bool n) (t : Bool) : Bool :=
  P.encode (Fin.last n) (Fin.snoc h t) y

/-- The last output is unavailable. We fill its position with false when
forming the current input table, retaining the entire older history. -/
private def currentTable {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (h : Word Bool (n+1)) (y : Word Bool n) (s : Bool) : Bool → Bool :=
  lastRule P (Fin.snoc h s) (Fin.snoc y false)

private theorem lastRule_snoc {n : ℕ} (P : Policy Bool Bool Bool (n+2)) (hP : P.delayed 2)
    (h : Word Bool (n+1)) (y : Word Bool n) (s z : Bool) :
    lastRule P (Fin.snoc h s) (Fin.snoc y z) = currentTable P h y s := by
  funext t
  exact Policy.delayed_snoc hP _ y z false

/-- Expected dependence of the final input on the next state. The weight is
the joint law of the states through that use and the preceding outputs. -/
def expectedLookahead : {n : ℕ} → Policy Bool Bool Bool n → ℝ
  | 0, _ => 0
  | n+1, P => ∑ h : Word Bool (n+1), ∑ y : Word Bool n,
      prefixJoint channel P.dropLast h y * usesNext (lastRule P h y)

theorem expectedLookahead_nonneg {n : ℕ} (P : Policy Bool Bool Bool n) :
    0 ≤ expectedLookahead P := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (prefixJoint_nonneg _ _ _ _) (usesNext_nonneg _)

/-- Sum out just the most recent output. The current table is constant in
that output, so each of its two rows receives weight one half. -/
private theorem expectedLookahead_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (hP : P.delayed 2) :
    expectedLookahead P = ∑ h : Word Bool (n+1), ∑ y : Word Bool n,
      prefixJoint channel P.dropLast.dropLast h y *
        ((usesNext (currentTable P h y false) + usesNext (currentTable P h y true))/2) := by
  rw [expectedLookahead, sum_words_succ]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm, sum_words_succ]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  have hs (s : Bool) :
      (∑ z : Bool, prefixJoint channel P.dropLast (Fin.snoc h s) (Fin.snoc y z) *
        usesNext (lastRule P (Fin.snoc h s) (Fin.snoc y z))) =
      prefixJoint channel P.dropLast.dropLast h y * (1/2) * usesNext (currentTable P h y s) := by
    simp only [prefixJoint_snoc, lastRule_snoc P hP]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Distribution.sum_one, mul_one, channel_prior_prob]
  simp_rw [hs]
  rw [Fintype.sum_bool]
  ring

/-- Once the older history is fixed, the previous output has the law
obtained by averaging its channel row over the fair current state. -/
private theorem geniePrefixMass_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (h : Word Bool (n+1)) (y : Word Bool n) (z : Bool) :
    geniePrefixMass channel P.dropLast h (Fin.snoc y z) =
      prefixJoint channel P.dropLast.dropLast h y *
        previousMass (h (Fin.last n)) (lastRule P.dropLast h y) z := by
  unfold geniePrefixMass previousMass lastRule
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [prefixJoint_snoc]
  ring

/-- The current conditional law uses the same table for either preceding
output. Only positive-mass histories require division. -/
private theorem genieNextProb_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (hP : P.delayed 2) (h : Word Bool (n+1)) (y : Word Bool n) (z w : Bool)
    (hm : geniePrefixMass channel P.dropLast h (Fin.snoc y z) ≠ 0) :
    genieNextProb channel P h (Fin.snoc y z) w =
      pairMass (h (Fin.last n)) (lastRule P.dropLast h y) (currentTable P h y)
        z w / previousMass (h (Fin.last n)) (lastRule P.dropLast h y) z := by
  rw [geniePrefixMass_pair P] at hm
  unfold genieNextProb pairMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  unfold genieBelief genieTransition
  rw [prefixJoint_snoc, geniePrefixMass_pair P]
  have hcur (u : Word Bool (n+3)) := Policy.delayed_snoc hP u y z false
  simp only [currentTable, lastRule, hcur] at hm ⊢
  field_simp [left_ne_zero_of_mul hm, right_ne_zero_of_mul hm]

private theorem genieStepCost_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (hP : P.delayed 2) :
    genieStepCost channel P fairBit =
      ∑ h : Word Bool (n+1), ∑ y : Word Bool n, prefixJoint channel P.dropLast.dropLast h y *
        pairCost (h (Fin.last n)) (lastRule P.dropLast h y) (currentTable P h y) := by
  unfold genieStepCost
  apply Finset.sum_congr rfl
  intro h _
  rw [sum_words_succ]
  apply Finset.sum_congr rfl
  intro y _
  rw [pairCost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hm : geniePrefixMass channel P.dropLast h (Fin.snoc y z) = 0
  · rw [geniePrefixMass_pair P] at hm
    rw [geniePrefixMass_pair P, ← mul_assoc, hm, zero_mul, zero_mul]
  · have he : genieNextProb channel P h (Fin.snoc y z) = _ :=
      funext (fun w => genieNextProb_pair P hP h y z w hm)
    rw [he, geniePrefixMass_pair P, mul_assoc]

private theorem sum_empty_word (f : Word Bool 0 → ℝ) (h : Word Bool 0) :
    (∑ y, f y) = f h := by
  rw [Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

private theorem genieStepCost_first (P : Policy Bool Bool Bool 1) :
    genieStepCost channel P fairBit + lookaheadCredit * expectedLookahead P ≤
      nonfeedbackRate := by
  let h : Word Bool 0 := fun i => Fin.elim0 i
  let f (s : Bool) := lastRule P (Fin.snoc h s) h
  have hm : geniePrefixMass channel P.dropLast h h = 1 := by
    have hmarg := geniePrefixMass_sum_y channel P.dropLast h
    rw [sum_empty_word _ h] at hmarg
    simpa [iidMass] using hmarg
  have hk : genieNextProb channel P h h = fun z =>
      ∑ s : Bool, channel.prior.prob s *
        ∑ t : Bool, channel.prior.prob t * (channel.row (f s t) s).prob z := by
    funext z
    rw [genieNextProb, genieBelief_zero]
    rfl
  have hcost : genieStepCost channel P fairBit =
      finiteKL (fun z => ∑ s : Bool, channel.prior.prob s *
        ∑ t : Bool, channel.prior.prob t * (channel.row (f s t) s).prob z) fairBit.prob := by
    unfold genieStepCost
    rw [sum_empty_word _ h, sum_empty_word _ h, hm, one_mul, hk]
  have hnext : expectedLookahead P = (usesNext (f false) + usesNext (f true))/2 := by
    rw [expectedLookahead, sum_words_succ, sum_empty_word _ h, Fintype.sum_bool,
      sum_empty_word _ h, sum_empty_word _ h]
    simp [prefixJoint, iidMass, pathMass, f]
    ring
  rw [hcost, hnext]
  linarith only [freshCost_le f]

private theorem genieStepCost_le {n : ℕ} (P : Policy Bool Bool Bool (n+1)) (hP : P.delayed 2) :
    genieStepCost channel P fairBit + lookaheadCredit * expectedLookahead P ≤
      nonfeedbackRate + lookaheadCredit * expectedLookahead P.dropLast := by
  cases n with
  | zero =>
    simpa only [expectedLookahead, mul_zero, add_zero] using genieStepCost_first P
  | succ n =>
    rw [genieStepCost_pair P hP, expectedLookahead_pair P hP, expectedLookahead]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ h : Word Bool (n+1), ∑ y : Word Bool n,
          (prefixJoint channel P.dropLast.dropLast h y * nonfeedbackRate +
           lookaheadCredit * (prefixJoint channel P.dropLast.dropLast h y *
             usesNext (lastRule P.dropLast h y))) := by
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro y _
        have hpair := mul_le_mul_of_nonneg_left
          (pairCost_le (h (Fin.last n)) (lastRule P.dropLast h y) (currentTable P h y))
          (prefixJoint_nonneg channel P.dropLast.dropLast h y)
        linarith only [hpair]
      _ = _ := by
        have hmass : (∑ h, ∑ y, prefixJoint channel P.dropLast.dropLast h y) = 1 := by
          rw [Finset.sum_comm]
          exact policyOutputMass_sum channel _
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]

/-- The correction terms telescope even if the encoder uses all outputs
except the most recent one. -/
theorem delayed_block_divergence_le {n : ℕ} (P : Policy Bool Bool Bool n)
    (hP : P.delayed 2) :
    finiteKL (policyOutputMass channel P) (iidMass fairBit) +
      lookaheadCredit * expectedLookahead P ≤ n * nonfeedbackRate := by
  induction n with
  | zero =>
    have hout (y : Word Bool 0) : policyOutputMass channel P y = 1 := by
      simp [policyOutputMass, pathMass, iidMass_sum]
    simp [finiteKL, hout, iidMass, expectedLookahead]
  | succ n ih =>
    have hprev := ih P.dropLast (Policy.delayed_dropLast hP)
    have hcost := blockKL_snoc_le_genie_zeroSupport channel P fairBit fairBit_pos
    have hstep := genieStepCost_le P hP
    push_cast
    linarith

theorem nonfeedback_block_divergence_le {n : ℕ} (P : Policy Bool Bool Bool n)
    (hP : P.noFeedback) :
    finiteKL (policyOutputMass channel P) (iidMass fairBit) +
      lookaheadCredit * expectedLookahead P ≤ n * nonfeedbackRate :=
  delayed_block_divergence_le P (Policy.noFeedback_delayed hP 2)

private theorem divergence_le (n : ℕ) (P : Policy Bool Bool Bool n) (hP : P.delayed 2) :
    finiteKL (policyOutputMass channel P) (iidMass fairBit) ≤ n * nonfeedbackRate :=
  (le_add_of_nonneg_right (mul_nonneg lookaheadCredit_nonneg
    (expectedLookahead_nonneg P))).trans (delayed_block_divergence_le P hP)

/-- The delay-two converse includes the no-feedback case. -/
theorem nonfeedback_capacity_le : capacity channel false ≤ nonfeedbackRate := by
  apply capacity_le_of_divergenceBound channel false fairBit fairBit_pos
    nonfeedbackRate nonfeedbackRate_nonneg
  exact fun n P hP => divergence_le n P (Policy.noFeedback_delayed (hP rfl) 2)

/-- At every delay of at least two uses, the encoder cannot improve on
the state-blind rate, even when it keeps every available past output. -/
theorem delayed_capacity_le {d : ℕ} (hd : 2 ≤ d) :
    delayedCapacity channel d ≤ nonfeedbackRate :=
  delayedCapacity_le_of_divergence channel hd fairBit fairBit_pos
    nonfeedbackRate nonfeedbackRate_nonneg divergence_le

end FeedbackGain.ZS
