import ZSNonfeedbackStep
import OperationalZeroSupport

/-! Operational nonfeedback converse for the ZS channel. Conditioning on the
past state word reduces the one-step cost to two successive output bits. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational

/-- With the states through the final use fixed by `h`, this gives the final
input as a function of the state immediately after that use. -/
private def lastRule {n : ℕ} (P : Policy Bool Bool Bool (n+1)) (h : Word Bool (n+1))
    (t : Bool) : Bool :=
  P.encode (Fin.last n) (Fin.snoc h t) (fun _ => false)

private theorem lastRule_eq {n : ℕ} (P : Policy Bool Bool Bool (n+1)) (hP : P.noFeedback)
    (h : Word Bool (n+1)) (t : Bool) (y : Word Bool n) :
    P.encode (Fin.last n) (Fin.snoc h t) y = lastRule P h t :=
  hP _ _ _ _

/-- Average over the state word through the final use of the indicator that
the final input depends on the next state. The empty policy has zero credit. -/
def expectedLookahead : {n : ℕ} → Policy Bool Bool Bool n → ℝ
  | 0, _ => 0
  | n+1, P => ∑ h : Word Bool (n+1), iidMass channel.prior h * usesNext (lastRule P h)

theorem expectedLookahead_nonneg {n : ℕ} (P : Policy Bool Bool Bool n) :
    0 ≤ expectedLookahead P := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => channel.prior.nonneg _) (usesNext_nonneg _)

private theorem iidMass_snoc {n : ℕ} (h : Word Bool n) (s : Bool) :
    iidMass channel.prior (Fin.snoc h s) = iidMass channel.prior h * (1/2) := by
  simp only [iidMass, Fin.prod_univ_castSucc, channel_prior_prob]

private theorem expectedLookahead_succ {n : ℕ} (P : Policy Bool Bool Bool (n+1)) :
    expectedLookahead P = ∑ h : Word Bool n, iidMass channel.prior h *
      ((usesNext (lastRule P (Fin.snoc h false)) + usesNext (lastRule P (Fin.snoc h true))) / 2) := by
  change (∑ h : Word Bool (n+1), iidMass channel.prior h * usesNext (lastRule P h)) = _
  rw [sum_words_succ]
  simp only [iidMass_snoc, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- When the older state word and output history are fixed, the previous
output has the distribution defining `previousMass`. -/
private theorem geniePrefixMass_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (hP : P.noFeedback) (h : Word Bool (n+1)) (y : Word Bool n) (z : Bool) :
    geniePrefixMass channel P.dropLast h (Fin.snoc y z) =
      prefixJoint channel P.dropLast.dropLast h y *
        previousMass (h (Fin.last n)) (lastRule P.dropLast h) z := by
  unfold geniePrefixMass previousMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [prefixJoint_snoc, lastRule_eq _ (Policy.noFeedback_dropLast hP)]
  ring

/-- In one-based notation, `h` ends at state `Sₙ₊₁`, `z` is output
`Yₙ₊₁`, and `w` is output `Yₙ₊₂`. The ratio conditions the final
output on `z` and the earlier history. -/
private theorem genieNextProb_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (hP : P.noFeedback) (h : Word Bool (n+1)) (y : Word Bool n) (z w : Bool)
    (hm : geniePrefixMass channel P.dropLast h (Fin.snoc y z) ≠ 0) :
    genieNextProb channel P h (Fin.snoc y z) w =
      pairMass (h (Fin.last n)) (lastRule P.dropLast h) (fun s => lastRule P (Fin.snoc h s))
        z w / previousMass (h (Fin.last n)) (lastRule P.dropLast h) z := by
  rw [geniePrefixMass_pair P hP] at hm
  unfold genieNextProb pairMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  unfold genieBelief genieTransition
  rw [prefixJoint_snoc, geniePrefixMass_pair P hP,
    lastRule_eq _ (Policy.noFeedback_dropLast hP)]
  simp only [lastRule_eq _ hP]
  field_simp [left_ne_zero_of_mul hm, right_ne_zero_of_mul hm]

private theorem genieStepCost_pair {n : ℕ} (P : Policy Bool Bool Bool (n+2))
    (hP : P.noFeedback) :
    genieStepCost channel P fairBit =
      ∑ h : Word Bool (n+1), iidMass channel.prior h *
        pairCost (h (Fin.last n)) (lastRule P.dropLast h) (fun s => lastRule P (Fin.snoc h s)) := by
  unfold genieStepCost
  apply Finset.sum_congr rfl
  intro h _
  rw [sum_words_succ]
  have hterm (y : Word Bool n) (z : Bool) :
      geniePrefixMass channel P.dropLast h (Fin.snoc y z) *
        finiteKL (genieNextProb channel P h (Fin.snoc y z)) fairBit.prob =
      prefixJoint channel P.dropLast.dropLast h y *
        (previousMass (h (Fin.last n)) (lastRule P.dropLast h) z *
          finiteKL
            (fun w => pairMass (h (Fin.last n)) (lastRule P.dropLast h)
              (fun s => lastRule P (Fin.snoc h s)) z w /
              previousMass (h (Fin.last n)) (lastRule P.dropLast h) z)
            fairBit.prob) := by
    by_cases hm : geniePrefixMass channel P.dropLast h (Fin.snoc y z) = 0
    · rw [geniePrefixMass_pair P hP] at hm
      rw [geniePrefixMass_pair P hP, ← mul_assoc, hm, zero_mul, zero_mul]
    · have he : genieNextProb channel P h (Fin.snoc y z) = _ :=
        funext (fun w => genieNextProb_pair P hP h y z w hm)
      simp only [he, geniePrefixMass_pair P hP, mul_assoc]
  simp only [hterm, ← Finset.mul_sum]
  change (∑ y, prefixJoint channel P.dropLast.dropLast h y *
      pairCost (h (Fin.last n)) (lastRule P.dropLast h) (fun s => lastRule P (Fin.snoc h s))) = _
  rw [← Finset.sum_mul]
  simp only [prefixJoint, ← Finset.mul_sum, pathMass_sum, mul_one]

private theorem sum_empty_word (f : Word Bool 0 → ℝ) (h : Word Bool 0) :
    (∑ y, f y) = f h := by
  rw [Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

private theorem genieStepCost_first (P : Policy Bool Bool Bool 1) (hP : P.noFeedback) :
    genieStepCost channel P fairBit + lookaheadCredit * expectedLookahead P ≤
      nonfeedbackRate := by
  let h : Word Bool 0 := fun i => Fin.elim0 i
  let f (s : Bool) := lastRule P (Fin.snoc h s)
  have hm : geniePrefixMass channel P.dropLast h h = 1 := by
    have hmarg := geniePrefixMass_sum_y channel P.dropLast h
    rw [sum_empty_word _ h] at hmarg
    simpa [iidMass] using hmarg
  have hk : genieNextProb channel P h h = fun z =>
      ∑ s : Bool, channel.prior.prob s *
        ∑ t : Bool, channel.prior.prob t * (channel.row (f s t) s).prob z := by
    funext z
    rw [genieNextProb, genieBelief_zero]
    simp only [genieTransition, lastRule_eq _ hP, f]
  have hcost : genieStepCost channel P fairBit =
      finiteKL (fun z => ∑ s : Bool, channel.prior.prob s *
        ∑ t : Bool, channel.prior.prob t * (channel.row (f s t) s).prob z) fairBit.prob := by
    change (∑ h' : Word Bool 0, ∑ y : Word Bool 0,
      geniePrefixMass channel P.dropLast h' y * finiteKL (genieNextProb channel P h' y)
        fairBit.prob) = _
    rw [sum_empty_word _ h, sum_empty_word _ h, hm, one_mul, hk]
  have hnext : expectedLookahead P = (usesNext (f false) + usesNext (f true))/2 := by
    rw [expectedLookahead_succ, sum_empty_word _ h]
    simp [iidMass, f]
  rw [hcost, hnext]
  linarith only [freshCost_le f]

private theorem genieStepCost_le {n : ℕ} (P : Policy Bool Bool Bool (n+1)) (hP : P.noFeedback) :
    genieStepCost channel P fairBit + lookaheadCredit * expectedLookahead P ≤
      nonfeedbackRate + lookaheadCredit * expectedLookahead P.dropLast := by
  cases n with
  | zero =>
    simpa only [expectedLookahead, mul_zero, add_zero] using genieStepCost_first P hP
  | succ n =>
    rw [genieStepCost_pair P hP, expectedLookahead_succ P]
    rw [show expectedLookahead P.dropLast =
      ∑ h : Word Bool (n+1), iidMass channel.prior h * usesNext (lastRule P.dropLast h) from rfl]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ h : Word Bool (n+1), iidMass channel.prior h *
          (nonfeedbackRate + lookaheadCredit * usesNext (lastRule P.dropLast h)) := by
        apply Finset.sum_le_sum
        intro h _
        have hmass : 0 ≤ iidMass channel.prior h :=
          Finset.prod_nonneg fun _ _ => channel.prior.nonneg _
        have hpair := mul_le_mul_of_nonneg_left
          (pairCost_le (h (Fin.last n)) (lastRule P.dropLast h)
            (fun s => lastRule P (Fin.snoc h s))) hmass
        linarith only [hpair]
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, iidMass_sum, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro h _
        ring

/-- The one-step bounds telescope over an arbitrary nonfeedback policy. -/
theorem nonfeedback_block_divergence_le {n : ℕ} (P : Policy Bool Bool Bool n)
    (hP : P.noFeedback) :
    finiteKL (policyOutputMass channel P) (iidMass fairBit) +
      lookaheadCredit * expectedLookahead P ≤ n * nonfeedbackRate := by
  induction n with
  | zero =>
    have hout (y : Word Bool 0) : policyOutputMass channel P y = 1 := by
      simp [policyOutputMass, pathMass, iidMass_sum]
    simp [finiteKL, hout, iidMass, expectedLookahead]
  | succ n ih =>
    have hprev := ih P.dropLast (Policy.noFeedback_dropLast hP)
    have hcost := blockKL_snoc_le_genie_zeroSupport channel P fairBit fairBit_pos
    have hstep := genieStepCost_le P hP
    push_cast
    linarith

/-- Even a policy with access to the state beyond its final use cannot exceed
the stated nonfeedback rate. The final lookahead credit is nonnegative. -/
theorem nonfeedback_capacity_le : capacity channel false ≤ nonfeedbackRate := by
  apply capacity_le_of_divergenceBound channel false fairBit fairBit_pos
    nonfeedbackRate nonfeedbackRate_nonneg
  intro n P hP
  have hb := nonfeedback_block_divergence_le P (hP rfl)
  have hcredit := mul_nonneg lookaheadCredit_nonneg (expectedLookahead_nonneg P)
  linarith

end FeedbackGain.ZS
