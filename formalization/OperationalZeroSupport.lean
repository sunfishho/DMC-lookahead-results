import OperationalConverse
import OperationalDisintegration
import OperationalGenie

/-! The KL chain rule and the potential bound when output histories may
have zero probability. The converse uses the one-use bound at histories
of positive probability. -/

noncomputable section

namespace FeedbackGain.Operational

open Finset

variable {S X Y : Type} [Fintype S] [Fintype Y] {n : ℕ}

theorem nextOutputProb_nonneg (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (z : Y) : 0 ≤ nextOutputProb W P y z :=
  div_nonneg (policyOutputMass_nonneg W P _) (policyOutputMass_nonneg W P.dropLast y)

theorem nextOutputProb_sum_of_pos (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (hy : 0 < policyOutputMass W P.dropLast y) :
    ∑ z : Y, nextOutputProb W P y z = 1 := by
  simp only [nextOutputProb, ← Finset.sum_div, policyOutputMass_marginal, div_self hy.ne']

theorem frontBelief_sum_of_pos (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (hy : 0 < policyOutputMass W P y) :
    ∑ s, frontBelief W P y s = 1 := by
  simp only [frontBelief, ← Finset.sum_div]
  rw [Finset.sum_comm, ← sum_words_succ (fun s => prefixJoint W P s y)]
  exact div_self hy.ne'

theorem policyOutputMass_snoc_le (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (z : Y) :
    policyOutputMass W P (Fin.snoc y z) ≤ policyOutputMass W P.dropLast y := by
  rw [← policyOutputMass_marginal W P y]
  exact Finset.single_le_sum (fun z _ => policyOutputMass_nonneg W P (Fin.snoc y z))
    (Finset.mem_univ z)

theorem policyOutputMass_mul_nextOutputProb (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (z : Y) :
    policyOutputMass W P.dropLast y * nextOutputProb W P y z =
      policyOutputMass W P (Fin.snoc y z) := by
  by_cases hy : policyOutputMass W P.dropLast y = 0
  · rw [hy, zero_mul]
    exact le_antisymm (policyOutputMass_snoc_le W P y z |>.trans_eq hy)
      (policyOutputMass_nonneg W P _) |>.symm
  · rw [nextOutputProb, mul_comm, div_mul_cancel₀ _ hy]

theorem blockKL_snoc_zeroSupport (W : StateChannel S X Y)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (P : Policy S X Y (n+1)) :
    finiteKL (policyOutputMass W P) (iidMass q) =
      finiteKL (policyOutputMass W P.dropLast) (iidMass q) +
        ∑ y : Word Y n, policyOutputMass W P.dropLast y *
          finiteKL (nextOutputProb W P y) q.prob := by
  classical
  let r := policyOutputMass W P.dropLast
  let p (y : Word Y n) (z : Y) := if r y = 0 then q.prob z else nextOutputProb W P y z
  have hn (y : Word Y n) : 0 ≤ r y := policyOutputMass_nonneg W P.dropLast y
  have hprod (y : Word Y n) (z : Y) :
      r y * p y z = policyOutputMass W P (Fin.snoc y z) := by
    rw [← policyOutputMass_mul_nextOutputProb W P y z]
    change r y * p y z = r y * nextOutputProb W P y z
    by_cases hy : r y = 0 <;> simp [p, hy]
  have hqprod (y : Word Y n) (z : Y) :
      iidMass q (Fin.snoc y z) = iidMass q y * q.prob z := by
    simp [iidMass, Fin.prod_univ_castSucc]
  have hsum (y : Word Y n) : ∑ z, p y z = 1 := by
    rcases (hn y).eq_or_lt with hy | hy
    · simp [p, ← hy, q.sum_one]
    · simpa [p, hy.ne'] using nextOutputProb_sum_of_pos W P y hy
  have hKL (y : Word Y n) :
      r y * finiteKL (p y) q.prob = r y * finiteKL (nextOutputProb W P y) q.prob := by
    by_cases hy : r y = 0 <;> simp [p, hy]
  have hc := finiteKL_chain r (iidMass q) p (fun _ => q.prob)
    (fun y => Finset.prod_pos fun _ _ => hq _) (fun _ z => hq z) hsum
  simp_rw [hKL] at hc
  unfold finiteKL at hc ⊢
  rw [sum_words_succ]
  simpa only [Fintype.sum_prod_type, hprod, hqprod] using hc

theorem expectedPotential_snoc_zeroSupport (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (φ : (S → ℝ) → ℝ) :
    expectedPotential W P φ = ∑ y : Word Y n, policyOutputMass W P.dropLast y *
      ∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z)) := by
  rw [expectedPotential, sum_words_succ]
  simp only [Finset.mul_sum, ← mul_assoc, policyOutputMass_mul_nextOutputProb]

theorem blockPotentialBound_zeroSupport (W : StateChannel S X Y) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (φ : (S → ℝ) → ℝ) (C : ℝ)
    (hstep : ∀ n (P : Policy S X Y (n+1)), (fb = false → P.noFeedback) → ∀ y,
      0 < policyOutputMass W P.dropLast y →
        finiteKL (nextOutputProb W P y) q.prob +
          (∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z))) -
          φ (frontBelief W P.dropLast y) ≤ C)
    (n : ℕ) (P : Policy S X Y n) (hP : fb = false → P.noFeedback) :
    finiteKL (policyOutputMass W P) (iidMass q) + expectedPotential W P φ ≤
      n * C + φ W.prior.prob := by
  classical
  induction n with
  | zero =>
    let : Unique (Word Y 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    have hout (y : Word Y 0) : policyOutputMass W P y = 1 := by
      simp [policyOutputMass, pathMass, iidMass_sum]
    simp [finiteKL, expectedPotential, hout, iidMass, frontBelief_zero]
  | succ n ih =>
    have hpre := ih P.dropLast (fun hfb => Policy.noFeedback_dropLast (hP hfb))
    have hweighted (y : Word Y n) : policyOutputMass W P.dropLast y *
        (finiteKL (nextOutputProb W P y) q.prob +
          (∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z))) -
          φ (frontBelief W P.dropLast y)) ≤ policyOutputMass W P.dropLast y * C := by
      rcases (policyOutputMass_nonneg W P.dropLast y).eq_or_lt with hy | hy
      · simp [← hy]
      · exact mul_le_mul_of_nonneg_left (hstep n P hP y hy) hy.le
    have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ => hweighted y
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, policyOutputMass_sum, one_mul] at hs
    rw [blockKL_snoc_zeroSupport W q hq, expectedPotential_snoc_zeroSupport W]
    rw [expectedPotential] at hpre
    push_cast
    linarith only [hpre, hs]

theorem capacity_le_of_potential_zeroSupport (W : StateChannel S X Y) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (φ : (S → ℝ) → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hmin : ∀ p, (∀ s, 0 ≤ p s) → (∑ s, p s = 1) → φ W.prior.prob ≤ φ p)
    (hstep : ∀ n (P : Policy S X Y (n+1)), (fb = false → P.noFeedback) → ∀ y,
      0 < policyOutputMass W P.dropLast y →
        finiteKL (nextOutputProb W P y) q.prob +
          (∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z))) -
          φ (frontBelief W P.dropLast y) ≤ C) :
    capacity W fb ≤ C := by
  apply capacity_le_of_divergenceBound W fb q hq C hC
  intro n P hP
  have hb := blockPotentialBound_zeroSupport W fb q hq φ C hstep n P hP
  have hE : φ W.prior.prob ≤ expectedPotential W P φ := by
    unfold expectedPotential
    calc
      _ = ∑ y : Word Y n, policyOutputMass W P y * φ W.prior.prob := by
        rw [← Finset.sum_mul, policyOutputMass_sum, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        rcases (policyOutputMass_nonneg W P y).eq_or_lt with hy | hy
        · simp [← hy]
        · exact mul_le_mul_of_nonneg_left
            (hmin _ (frontBelief_nonneg W P y) (frontBelief_sum_of_pos W P y hy)) hy.le
  linarith

theorem updatedBelief_eq_joint_div_zeroSupport (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (z : Y) (t : S) :
    frontBelief W P (Fin.snoc y z) t = oneUseJoint W P y t z / nextOutputProb W P y z := by
  change frontStateMass W P (Fin.snoc y z) t / policyOutputMass W P (Fin.snoc y z) = _
  unfold oneUseJoint nextOutputProb
  by_cases hy : policyOutputMass W P.dropLast y = 0
  · have hz := (policyOutputMass_snoc_le W P y z).trans_eq hy
    have hzero := le_antisymm hz (policyOutputMass_nonneg W P (Fin.snoc y z))
    simp [hy, hzero]
  · by_cases hz : policyOutputMass W P (Fin.snoc y z) = 0
    · simp [hz]
    · field_simp [hy, hz]

variable [Fintype X] [DecidableEq X]

/-- Complete the conditional input distribution at a state of zero
conditional mass by choosing one fixed input there. -/
def completedConditionalInput (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (s t : S) (x₀ x : X) : ℝ :=
  if frontStateMass W P.dropLast y s = 0 then
    (if x₀ = x then 1 else 0)
  else conditionalInput W P y s t x

omit [Fintype X] in
theorem completedConditionalInput_nonneg (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (s t : S) (x₀ x : X) :
    0 ≤ completedConditionalInput W P y s t x₀ x := by
  unfold completedConditionalInput
  split
  · split <;> positivity
  · exact conditionalInput_nonneg W P y s t x

theorem completedConditionalInput_sum (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (s t : S) (x₀ : X) :
    ∑ x, completedConditionalInput W P y s t x₀ x = 1 := by
  classical
  by_cases hs : frontStateMass W P.dropLast y s = 0
  · simp [completedConditionalInput, hs]
  · simpa [completedConditionalInput, hs] using conditionalInput_sum W P y s t hs

omit [Fintype X] [DecidableEq X] in
private theorem frontBelief_mul_historyGivenState (W : StateChannel S X Y)
    (P : Policy S X Y n) (y : Word Y n) (s : S) (h : Word S n) :
    frontBelief W P y s * historyGivenState W P y s h =
      prefixJoint W P (Fin.snoc h s) y / policyOutputMass W P y := by
  classical
  change (frontStateMass W P y s / policyOutputMass W P y) *
    (prefixJoint W P (Fin.snoc h s) y / frontStateMass W P y s) = _
  by_cases hs : frontStateMass W P y s = 0
  · have hh : prefixJoint W P (Fin.snoc h s) y ≤ frontStateMass W P y s :=
      Finset.single_le_sum (fun w _ => prefixJoint_nonneg W P (Fin.snoc w s) y)
        (Finset.mem_univ h)
    have hzero := le_antisymm (hh.trans_eq hs) (prefixJoint_nonneg W P (Fin.snoc h s) y)
    simp [hzero, hs]
  · rw [div_mul_div_comm, mul_comm (frontStateMass W P y s), mul_div_mul_right _ _ hs]

theorem oneUseJoint_eq_zeroSupport (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (t : S) (z : Y) :
    oneUseJoint W P y t z = W.prior.prob t *
      ∑ s, frontBelief W P.dropLast y s * ∑ x, conditionalInput W P y s t x *
        (W.row x s).prob z := by
  classical
  unfold oneUseJoint frontStateMass
  rw [sum_words_succ]
  simp only [prefixJoint_snoc, Fin.snoc_last, Finset.sum_div,
    conditionalInput_expectation, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word S n)))
    (t := (Finset.univ : Finset S))]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro h _
  change prefixJoint W P.dropLast (Fin.snoc h s) y * W.prior.prob t *
      (W.row (lastInput P y h s t) s).prob z / policyOutputMass W P.dropLast y =
    W.prior.prob t * (frontBelief W P.dropLast y s *
        (historyGivenState W P.dropLast y s h * (W.row (lastInput P y h s t) s).prob z))
  rw [← mul_assoc (frontBelief W P.dropLast y s), frontBelief_mul_historyGivenState]
  ring

theorem oneUseJoint_eq_completedConditionalInput (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (t : S) (z : Y) (x₀ : X) :
    oneUseJoint W P y t z = W.prior.prob t *
      ∑ s, frontBelief W P.dropLast y s * ∑ x, completedConditionalInput W P y s t x₀ x *
        (W.row x s).prob z := by
  rw [oneUseJoint_eq_zeroSupport W P y t z]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : frontStateMass W P.dropLast y s = 0
  · have hb : frontBelief W P.dropLast y s = 0 := by
      change frontStateMass W P.dropLast y s / policyOutputMass W P.dropLast y = 0
      rw [hs, zero_div]
    simp [hb]
  · simp [completedConditionalInput, hs]

omit [Fintype X] [DecidableEq X]

theorem genieBelief_sum_of_pos (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) (hm : 0 < geniePrefixMass W P h y) :
    ∑ s, genieBelief W P h y s = 1 := by
  simp only [genieBelief, ← Finset.sum_div]
  exact div_self hm.ne'

theorem genieBelief_weight_zeroSupport (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) (s : S) :
    geniePrefixMass W P h y * genieBelief W P h y s =
      prefixJoint W P (Fin.snoc h s) y := by
  classical
  unfold genieBelief
  by_cases hm : geniePrefixMass W P h y = 0
  · have hs : prefixJoint W P (Fin.snoc h s) y ≤ geniePrefixMass W P h y :=
      Finset.single_le_sum (fun t _ => prefixJoint_nonneg W P (Fin.snoc h t) y)
        (Finset.mem_univ s)
    have hzero := le_antisymm (hs.trans_eq hm) (prefixJoint_nonneg W P (Fin.snoc h s) y)
    simp [hm, hzero]
  · rw [mul_comm, div_mul_cancel₀ _ hm]

theorem geniePrefixMass_snoc_zeroSupport (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (h : Word S n) (y : Word Y n) (s : S) (z : Y) :
    geniePrefixMass W P (Fin.snoc h s) (Fin.snoc y z) =
      geniePrefixMass W P.dropLast h y *
        (genieBelief W P.dropLast h y s * genieTransition W P h y s z) := by
  rw [← mul_assoc, genieBelief_weight_zeroSupport]
  unfold geniePrefixMass genieTransition
  simp_rw [prefixJoint_snoc, Fin.snoc_last, Finset.mul_sum, mul_assoc]

theorem genieBelief_snoc_of_pos (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (h : Word S n) (y : Word Y n) (s t : S) (z : Y)
    (hm : 0 < geniePrefixMass W P (Fin.snoc h s) (Fin.snoc y z)) :
    genieBelief W P (Fin.snoc h s) (Fin.snoc y z) t =
      W.prior.prob t *
        (W.row (P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y) s).prob z /
          genieTransition W P h y s z := by
  have hmass := geniePrefixMass_snoc_zeroSupport W P h y s z
  rw [← mul_assoc, genieBelief_weight_zeroSupport] at hmass
  have hprev : prefixJoint W P.dropLast (Fin.snoc h s) y ≠ 0 := by
    intro hp
    rw [hp, zero_mul] at hmass
    exact hm.ne' hmass
  rw [genieBelief, hmass, prefixJoint_snoc, Fin.snoc_last, mul_assoc]
  exact mul_div_mul_left _ _ hprev

theorem nextOutputProb_genie_zeroSupport (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (z : Y) :
    nextOutputProb W P y z = ∑ h : Word S n,
      (geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y) *
        genieNextProb W P h y z := by
  rw [nextOutputProb, ← geniePrefixMass_sum_h W P, sum_words_succ]
  simp_rw [geniePrefixMass_snoc_zeroSupport W, ← Finset.mul_sum]
  simp only [genieNextProb, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem genieNextProb_divergence_bound_of_pos (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (q : Distribution Y) (hq : ∀ z, 0 < q.prob z)
    (y : Word Y n) (hy : 0 < policyOutputMass W P.dropLast y) :
    finiteKL (nextOutputProb W P y) q.prob ≤ ∑ h : Word S n,
      (geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y) *
        finiteKL (genieNextProb W P h y) q.prob := by
  simpa only [← nextOutputProb_genie_zeroSupport W P y] using
    finiteKL_mix_le (fun h => geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y)
      (fun h => genieNextProb W P h y) q.prob
      (fun h => div_nonneg (geniePrefixMass_nonneg W _ h y) hy.le)
      (by rw [← Finset.sum_div, geniePrefixMass_sum_h, div_self hy.ne'])
      (fun h z => genieNextProb_nonneg W P h y z) hq

theorem blockKL_snoc_le_genie_zeroSupport (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (q : Distribution Y) (hq : ∀ z, 0 < q.prob z) :
    finiteKL (policyOutputMass W P) (iidMass q) ≤
      finiteKL (policyOutputMass W P.dropLast) (iidMass q) + genieStepCost W P q := by
  classical
  rw [blockKL_snoc_zeroSupport W q hq]
  apply add_le_add_right
  unfold genieStepCost
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rcases (policyOutputMass_nonneg W P.dropLast y).eq_or_lt with hy | hy
  · have hz (h : Word S n) : geniePrefixMass W P.dropLast h y = 0 := by
      have hh : geniePrefixMass W P.dropLast h y ≤ policyOutputMass W P.dropLast y := by
        rw [← geniePrefixMass_sum_h W P.dropLast y]
        exact Finset.single_le_sum (fun h _ => geniePrefixMass_nonneg W P.dropLast h y)
          (Finset.mem_univ h)
      exact le_antisymm (hh.trans_eq hy.symm) (geniePrefixMass_nonneg W P.dropLast h y)
    simp [← hy, hz]
  · calc
      _ ≤ policyOutputMass W P.dropLast y * ∑ h : Word S n,
        (geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y) *
          finiteKL (genieNextProb W P h y) q.prob :=
        mul_le_mul_of_nonneg_left (genieNextProb_divergence_bound_of_pos W P q hq y hy) hy.le
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        field_simp [hy.ne']

end FeedbackGain.Operational
