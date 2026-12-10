import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Finite coding model for a state-dependent channel with one-step lookahead.
All rates are in nats per channel use. -/

noncomputable section

namespace FeedbackGain.Operational

open Finset

structure Distribution (α : Type) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_one : ∑ a, prob a = 1

variable {S X Y : Type} [Fintype S] [Fintype Y]

structure StateChannel (S X Y : Type) [Fintype S] [Fintype Y] where
  prior : Distribution S
  row : X → S → Distribution Y

abbrev Word (α : Type) (n : ℕ) := Fin n → α

def takeWord {α : Type} {k n : ℕ} (h : k ≤ n) (w : Word α n) : Word α k :=
  fun i => w (i.castLE h)

/-- Lean position `i` is use `i.val + 1` in one-based notation. The state
word has length `i.val + 2`, ending with the next state, and the output
word has length `i.val`, ending just before the current use. -/
structure Policy (S X Y : Type) (n : ℕ) where
  encode : (i : Fin n) → Word S (i.val + 2) → Word Y i.val → X

def Policy.noFeedback {n : ℕ} (P : Policy S X Y n) : Prop :=
  ∀ i s y y', P.encode i s y = P.encode i s y'

def Policy.inputAt {n : ℕ} (P : Policy S X Y n) (i : Fin n)
    (s : Word S (n+1)) (y : Word Y n) : X :=
  P.encode i (takeWord (by omega) s) (takeWord (by omega) y)

structure Code (S X Y : Type) (n m : ℕ) where
  policy : Fin m → Policy S X Y n
  decode : Word Y n → Fin m

def Code.allowed {n m : ℕ} (C : Code S X Y n m) (fb : Bool) : Prop :=
  fb = false → ∀ i, (C.policy i).noFeedback

def iidMass {α : Type} [Fintype α] (d : Distribution α) {n : ℕ} (a : Word α n) : ℝ :=
  ∏ i, d.prob (a i)

theorem prefix_snoc {α : Type} {n k : ℕ} (h : k ≤ n) (a : Word α n) (a' : α) :
    takeWord (show k ≤ n+1 from by omega) (Fin.snoc a a') = takeWord h a := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => α) a' a (i.castLE h)

theorem sum_words_succ {α : Type} [Fintype α] {n : ℕ} (f : Word α (n+1) → ℝ) :
    (∑ a, f a) = ∑ a : Word α n, ∑ a' : α, f (Fin.snoc a a') := by
  classical
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => α)) f, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem iidMass_sum {α : Type} [Fintype α] (d : Distribution α) (n : ℕ) :
    (∑ a : Word α n, iidMass d a) = 1 := by
  classical
  induction n with
  | zero =>
    letI : Unique (Word α 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    simp [iidMass]
  | succ n ih =>
    rw [sum_words_succ]
    have h (w : Word α n) (a : α) : iidMass d (Fin.snoc w a) = iidMass d w * d.prob a := by
      simp [iidMass, Fin.prod_univ_castSucc]
    simp_rw [h, ← Finset.mul_sum, d.sum_one, mul_one]
    exact ih

def StepLaw (Y : Type) [Fintype Y] (n : ℕ) :=
  (i : Fin n) → Word Y i.val → Distribution Y

def pathMass {n : ℕ} (K : StepLaw Y n) (y : Word Y n) : ℝ :=
  ∏ i : Fin n, (K i (takeWord (by omega) y)).prob (y i)

def StepLaw.dropLast {n : ℕ} (K : StepLaw Y (n+1)) : StepLaw Y n :=
  fun i => K i.castSucc

theorem pathMass_snoc {n : ℕ} (K : StepLaw Y (n+1)) (y : Word Y n) (z : Y) :
    pathMass K (Fin.snoc y z) = pathMass K.dropLast y * (K (Fin.last n) y).prob z := by
  rw [pathMass, Fin.prod_univ_castSucc, pathMass]
  simp only [StepLaw.dropLast, Fin.snoc_castSucc, Fin.snoc_last]
  have hp : takeWord (show n ≤ n+1 from by omega) (Fin.snoc y z) = y := by
    rw [prefix_snoc (le_refl n)]
    rfl
  simp_rw [hp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [prefix_snoc (Nat.le_of_lt i.isLt)]

theorem pathMass_sum {n : ℕ} (K : StepLaw Y n) : (∑ y, pathMass K y) = 1 := by
  classical
  induction n with
  | zero =>
    letI : Unique (Word Y 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    simp [pathMass]
  | succ n ih =>
    rw [sum_words_succ]
    simp_rw [pathMass_snoc, ← Finset.mul_sum, Distribution.sum_one, mul_one]
    exact ih K.dropLast

def policyStepLaw {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (s : Word S (n+1)) : StepLaw Y n :=
  fun i yp => W.row (P.encode i (takeWord (by omega) s) yp) (s i.castSucc)

def policyOutputMass {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) : ℝ :=
  ∑ s : Word S (n+1), iidMass W.prior s * pathMass (policyStepLaw W P s) y

theorem policyOutputMass_nonneg {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) : 0 ≤ policyOutputMass W P y := by
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => W.prior.nonneg (s i))
  · exact Finset.prod_nonneg (fun _ _ => Distribution.nonneg _ _)

theorem policyOutputMass_sum {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n) :
    (∑ y, policyOutputMass W P y) = 1 := by
  classical
  simp only [policyOutputMass]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, pathMass_sum, mul_one]
  exact iidMass_sum _ _

def policyOutput {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n) :
    Distribution (Word Y n) :=
  ⟨policyOutputMass W P, policyOutputMass_nonneg W P, policyOutputMass_sum W P⟩

def Policy.dropLast {n : ℕ} (P : Policy S X Y (n+1)) : Policy S X Y n :=
  ⟨fun i => P.encode i.castSucc⟩

def prefixJoint {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (s : Word S (n+1)) (y : Word Y n) : ℝ :=
  iidMass W.prior s * pathMass (policyStepLaw W P s) y

theorem prefixJoint_nonneg {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (s : Word S (n+1)) (y : Word Y n) :
    0 ≤ prefixJoint W P s y := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun _ _ => W.prior.nonneg _)
  · exact Finset.prod_nonneg (fun _ _ => Distribution.nonneg _ _)

theorem policyStepLaw_dropLast {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (s : Word S (n+1)) (t : S) :
    (policyStepLaw W P (Fin.snoc s t)).dropLast = policyStepLaw W P.dropLast s := by
  funext i yp
  simp only [policyStepLaw, Policy.dropLast, StepLaw.dropLast]
  rw [prefix_snoc (show i.val + 2 ≤ n+1 from by omega)]
  rw [Fin.snoc_castSucc]

theorem prefixJoint_snoc {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (s : Word S (n+1)) (t : S) (y : Word Y n) (z : Y) :
    prefixJoint W P (Fin.snoc s t) (Fin.snoc y z) =
      prefixJoint W P.dropLast s y * W.prior.prob t *
        (W.row (P.encode (Fin.last n) (Fin.snoc s t) y) (s (Fin.last n))).prob z := by
  simp only [prefixJoint, pathMass_snoc, policyStepLaw_dropLast]
  rw [show iidMass W.prior (Fin.snoc s t) = iidMass W.prior s * W.prior.prob t by
    simp [iidMass, Fin.prod_univ_castSucc]]
  have h : (policyStepLaw W P (Fin.snoc s t) (Fin.last n) y).prob z =
      (W.row (P.encode (Fin.last n) (Fin.snoc s t) y) (s (Fin.last n))).prob z := by
    simp only [policyStepLaw, Fin.snoc_castSucc]
    rfl
  rw [h]
  ring

/-- Joint law of the prior output sequence and the next output. The
new state `t` is drawn independently from `W.prior`. -/
theorem policyOutputMass_snoc {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) (z : Y) :
    policyOutputMass W P (Fin.snoc y z) =
      ∑ s : Word S (n+1), ∑ t : S, prefixJoint W P.dropLast s y * W.prior.prob t *
        (W.row (P.encode (Fin.last n) (Fin.snoc s t) y) (s (Fin.last n))).prob z := by
  change (∑ s, prefixJoint W P s (Fin.snoc y z)) = _
  rw [sum_words_succ]
  simp_rw [prefixJoint_snoc]

theorem policyOutputMass_marginal {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (y : Word Y n) :
    ∑ z : Y, policyOutputMass W P (Fin.snoc y z) = policyOutputMass W P.dropLast y := by
  simp_rw [policyOutputMass_snoc]
  rw [Finset.sum_comm]
  simp_rw [show ∀ s : Word S (n+1), (∑ z : Y, ∑ t : S,
      prefixJoint W P.dropLast s y * W.prior.prob t *
        (W.row (P.encode (Fin.last n) (Fin.snoc s t) y) (s (Fin.last n))).prob z) =
        prefixJoint W P.dropLast s y by
    intro s
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : S, prefixJoint W P.dropLast s y * W.prior.prob t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.mul_sum, Distribution.sum_one, mul_one]
      _ = _ := by rw [← Finset.mul_sum, Distribution.sum_one, mul_one]]
  rfl

def StateChannel.fullSupport (W : StateChannel S X Y) : Prop :=
  ∀ x s y, 0 < (W.row x s).prob y

theorem policyOutputMass_pos {n : ℕ} (W : StateChannel S X Y) (hW : W.fullSupport)
    (P : Policy S X Y n) (y : Word Y n) : 0 < policyOutputMass W P y := by
  classical
  have hs : ∃ s : Word S (n+1), 0 < iidMass W.prior s := by
    by_contra! h
    have hzero s : iidMass W.prior s = 0 := le_antisymm (h s)
      (Finset.prod_nonneg fun _ _ => W.prior.nonneg _)
    have hsum := iidMass_sum W.prior (n+1)
    simp [hzero] at hsum
  obtain ⟨s, hs⟩ := hs
  exact Finset.sum_pos' (fun t _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => W.prior.nonneg _)
    (Finset.prod_nonneg fun _ _ => Distribution.nonneg _ _))
    ⟨s, Finset.mem_univ s, mul_pos hs (Finset.prod_pos fun _ _ => hW _ _ _)⟩

def nextOutputProb {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (y : Word Y n) (z : Y) : ℝ :=
  policyOutputMass W P (Fin.snoc y z) / policyOutputMass W P.dropLast y

theorem nextOutputProb_sum {n : ℕ} (W : StateChannel S X Y) (hW : W.fullSupport)
    (P : Policy S X Y (n+1)) (y : Word Y n) :
    ∑ z : Y, nextOutputProb W P y z = 1 := by
  simp only [nextOutputProb, ← Finset.sum_div, policyOutputMass_marginal,
    div_self (policyOutputMass_pos W hW P.dropLast y).ne']

/-- After `n` outputs, the conditional distribution of the state at Lean
position `n`, which is the state for use `n + 1` in one-based notation. -/
def frontBelief {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) (s : S) : ℝ :=
  (∑ h : Word S n, prefixJoint W P (Fin.snoc h s) y) / policyOutputMass W P y

theorem frontBelief_nonneg {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y n) (y : Word Y n) (s : S) : 0 ≤ frontBelief W P y s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => prefixJoint_nonneg W P _ _)
    (policyOutputMass_nonneg W P y)

theorem frontBelief_sum {n : ℕ} (W : StateChannel S X Y) (hW : W.fullSupport)
    (P : Policy S X Y n) (y : Word Y n) : ∑ s, frontBelief W P y s = 1 := by
  simp only [frontBelief, ← Finset.sum_div]
  rw [Finset.sum_comm, ← sum_words_succ (fun s => prefixJoint W P s y)]
  exact div_self (policyOutputMass_pos W hW P y).ne'

theorem frontBelief_zero (W : StateChannel S X Y) (P : Policy S X Y 0) (y : Word Y 0) :
    frontBelief W P y = W.prior.prob := by
  classical
  funext s
  letI : Unique (Word S 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
  have hout : policyOutputMass W P y = 1 := by
    simp [policyOutputMass, pathMass, iidMass_sum]
  rw [frontBelief, hout, div_one]
  simp [prefixJoint, iidMass, pathMass]
  change W.prior.prob (Fin.snoc (α := fun _ => S) (default : Word S 0) s (Fin.last 0)) =
    W.prior.prob s
  rw [Fin.snoc_last]

omit [Fintype S] [Fintype Y] in
theorem Policy.noFeedback_dropLast {n : ℕ} {P : Policy S X Y (n+1)}
    (hP : P.noFeedback) : P.dropLast.noFeedback := fun i s y y' => hP i.castSucc s y y'

def Code.success {n m : ℕ} (W : StateChannel S X Y) (C : Code S X Y n m) : ℝ :=
  (∑ y, policyOutputMass W (C.policy (C.decode y)) y) / m

def Code.error {n m : ℕ} (W : StateChannel S X Y) (C : Code S X Y n m) : ℝ :=
  1 - C.success W

/-- Average error is taken under a uniform message. The rate is in nats. -/
def Achievable (W : StateChannel S X Y) (fb : Bool) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ m : ℕ, 0 < m ∧ ∃ C : Code S X Y n m,
      C.allowed fb ∧ r * n ≤ Real.log m ∧ C.error W ≤ δ

noncomputable def capacity (W : StateChannel S X Y) (fb : Bool) : ℝ :=
  sSup {r | Achievable W fb r}

end FeedbackGain.Operational
