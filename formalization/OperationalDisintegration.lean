import Operational

/-! The one-use marginal law of an arbitrary policy. At a fixed output
history, conditioning on the current and next state gives a stochastic
table, even when the policy remembers the entire state history. -/

noncomputable section

namespace FeedbackGain.Operational

open Finset

variable {S X Y : Type} [Fintype S] [Fintype Y] {n : ℕ}

def frontStateMass (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) : ℝ :=
  ∑ h : Word S n, prefixJoint W P (Fin.snoc h s) y

theorem frontStateMass_pos [Nonempty S] (W : StateChannel S X Y)
    (hW : W.fullSupport) (hπ : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y n) (y : Word Y n) (s : S) :
    0 < frontStateMass W P y s := by
  classical
  apply Finset.sum_pos (s := Finset.univ) _ Finset.univ_nonempty
  intro h _
  exact mul_pos (Finset.prod_pos fun _ _ => hπ _) (Finset.prod_pos fun _ _ => hW _ _ _)

def historyGivenState (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) (h : Word S n) : ℝ :=
  prefixJoint W P (Fin.snoc h s) y / frontStateMass W P y s

theorem historyGivenState_nonneg (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) (h : Word S n) : 0 ≤ historyGivenState W P y s h :=
  div_nonneg (prefixJoint_nonneg W P _ _) (Finset.sum_nonneg fun _ _ => prefixJoint_nonneg W P _ _)

theorem historyGivenState_sum (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) (h : frontStateMass W P y s ≠ 0) :
    ∑ w : Word S n, historyGivenState W P y s w = 1 := by
  simp only [historyGivenState, ← Finset.sum_div]
  exact div_self h

omit [Fintype S] [Fintype Y] in
def lastInput (P : Policy S X Y (n+1)) (y : Word Y n)
    (h : Word S n) (s t : S) : X :=
  P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y

variable [Fintype X] [DecidableEq X]

def conditionalInput (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (s t : S) (x : X) : ℝ :=
  ∑ h : Word S n, historyGivenState W P.dropLast y s h *
    if lastInput P y h s t = x then 1 else 0

omit [Fintype X] in
theorem conditionalInput_nonneg (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (s t : S) (x : X) : 0 ≤ conditionalInput W P y s t x := by
  apply Finset.sum_nonneg
  intro h _
  exact mul_nonneg (historyGivenState_nonneg W P.dropLast y s h) (by split <;> positivity)

theorem conditionalInput_expectation (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (s t : S) (f : X → ℝ) :
    (∑ x, conditionalInput W P y s t x * f x) =
      ∑ h : Word S n, historyGivenState W P.dropLast y s h * f (lastInput P y h s t) := by
  classical
  simp only [conditionalInput, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq]

theorem conditionalInput_sum (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (s t : S) (h : frontStateMass W P.dropLast y s ≠ 0) :
    ∑ x, conditionalInput W P y s t x = 1 := by
  simpa using (conditionalInput_expectation W P y s t (fun _ => 1)).trans
    (by simpa using historyGivenState_sum W P.dropLast y s h)

omit [Fintype X] in
theorem conditionalInput_of_lastInput (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (s t : S) (x x₀ : X) (hmass : frontStateMass W P.dropLast y s ≠ 0)
    (hf : ∀ h : Word S n, lastInput P y h s t = x₀) :
    conditionalInput W P y s t x = if x₀ = x then 1 else 0 := by
  simp only [conditionalInput, hf, ← Finset.sum_mul,
    historyGivenState_sum W P.dropLast y s hmass, one_mul]

/-- Joint law of the next state and next output after an output history. -/
def oneUseJoint (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (t : S) (z : Y) : ℝ :=
  frontStateMass W P (Fin.snoc y z) t / policyOutputMass W P.dropLast y

theorem oneUseJoint_eq (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (t : S) (z : Y) (hs : ∀ s, frontStateMass W P.dropLast y s ≠ 0) :
    oneUseJoint W P y t z = W.prior.prob t *
      ∑ s, frontBelief W P.dropLast y s * ∑ x, conditionalInput W P y s t x *
        (W.row x s).prob z := by
  classical
  unfold oneUseJoint frontStateMass
  rw [sum_words_succ]
  simp only [prefixJoint_snoc, Fin.snoc_last, Finset.sum_div,
    conditionalInput_expectation, Finset.mul_sum]
  rw [show (∑ h : Word S n, ∑ s : S,
        (prefixJoint W P.dropLast (Fin.snoc h s) y * W.prior.prob t *
          (W.row (P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y) s).prob z) /
            policyOutputMass W P.dropLast y) =
      ∑ s : S, ∑ h : Word S n,
        (prefixJoint W P.dropLast (Fin.snoc h s) y * W.prior.prob t *
          (W.row (P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y) s).prob z) /
            policyOutputMass W P.dropLast y from Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro h _
  change prefixJoint W P.dropLast (Fin.snoc h s) y * W.prior.prob t *
      (W.row (lastInput P y h s t) s).prob z / policyOutputMass W P.dropLast y =
    W.prior.prob t * ((frontStateMass W P.dropLast y s /
      policyOutputMass W P.dropLast y) *
        (historyGivenState W P.dropLast y s h * (W.row (lastInput P y h s t) s).prob z))
  unfold historyGivenState
  by_cases hp : policyOutputMass W P.dropLast y = 0
  · simp [hp]
  field_simp [hs s, hp]

omit [Fintype X] [DecidableEq X] in
theorem nextOutputProb_eq_sum_joint (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (z : Y) : nextOutputProb W P y z = ∑ t, oneUseJoint W P y t z := by
  unfold nextOutputProb oneUseJoint frontStateMass policyOutputMass
  change (∑ s, prefixJoint W P s (Fin.snoc y z)) / _ = _
  rw [sum_words_succ, Finset.sum_comm, Finset.sum_div]

omit [Fintype X] [DecidableEq X] in
theorem updatedBelief_eq_joint_div (W : StateChannel S X Y) (hW : W.fullSupport)
    (P : Policy S X Y (n+1)) (y : Word Y n) (z : Y) (t : S) :
    frontBelief W P (Fin.snoc y z) t = oneUseJoint W P y t z / nextOutputProb W P y z := by
  change frontStateMass W P (Fin.snoc y z) t / policyOutputMass W P (Fin.snoc y z) = _
  unfold oneUseJoint nextOutputProb
  field_simp [(policyOutputMass_pos W hW P.dropLast y).ne',
    (policyOutputMass_pos W hW P (Fin.snoc y z)).ne']

end FeedbackGain.Operational
