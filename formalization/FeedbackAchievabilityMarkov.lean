import FeedbackAchievabilityLaw

/-! Relating the finite coding model to a process whose state records the
conditional law of the current channel state. -/

namespace FeedbackGain.Achievability

open Operational
open scoped BigOperators

variable {S X Y : Type} [Fintype S] [Fintype Y]

noncomputable def markovJoint (W : StateChannel S X Y) (p : S → ℝ)
    (f : S → S → X) (y : Y) (t : S) : ℝ :=
  (∑ s, p s * (W.row (f s t) s).prob y) * W.prior.prob t

theorem prefixFront_snoc_markov (W : StateChannel S X Y) (hW : W.fullSupport)
    {n : ℕ} (P : Policy S X Y (n+1)) (w : Operational.Word Y n) (y : Y)
    (f : S → S → X)
    (hf : ∀ (s : Operational.Word S (n+1)) (t : S),
      P.encode (Fin.last n) (Fin.snoc s t) w = f (s (Fin.last n)) t) (t : S) :
    (∑ s : Operational.Word S (n+1), prefixJoint W P (Fin.snoc s t) (Fin.snoc w y)) =
      policyOutputMass W P.dropLast w *
        markovJoint W (frontBelief W P.dropLast w) f y t := by
  simp_rw [prefixJoint_snoc, hf]
  rw [sum_words_succ]
  rw [Finset.sum_comm]
  simp only [Fin.snoc_last]
  have he (s : S) :
      (∑ h : Operational.Word S n, prefixJoint W P.dropLast (Fin.snoc h s) w) =
        policyOutputMass W P.dropLast w * frontBelief W P.dropLast w s := by
    unfold frontBelief
    field_simp [(policyOutputMass_pos W hW P.dropLast w).ne']
  simp_rw [← Finset.sum_mul, he]
  unfold markovJoint
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem blockOutput_snoc_markov (W : StateChannel S X Y) (hW : W.fullSupport)
    {n : ℕ} (P : Policy S X Y (n+1)) (w : Operational.Word Y n) (y : Y)
    (f : S → S → X)
    (hf : ∀ (s : Operational.Word S (n+1)) (t : S),
      P.encode (Fin.last n) (Fin.snoc s t) w = f (s (Fin.last n)) t) :
    policyOutputMass W P (Fin.snoc w y) = policyOutputMass W P.dropLast w *
      ∑ t, markovJoint W (frontBelief W P.dropLast w) f y t := by
  change (∑ s, prefixJoint W P s (Fin.snoc w y)) = _
  rw [sum_words_succ, Finset.sum_comm]
  simp_rw [prefixFront_snoc_markov W hW P w y f hf, ← Finset.mul_sum]

theorem frontBelief_snoc_markov (W : StateChannel S X Y) (hW : W.fullSupport)
    {n : ℕ} (P : Policy S X Y (n+1)) (w : Operational.Word Y n) (y : Y)
    (f : S → S → X)
    (hf : ∀ (s : Operational.Word S (n+1)) (t : S),
      P.encode (Fin.last n) (Fin.snoc s t) w = f (s (Fin.last n)) t) (t : S) :
    frontBelief W P (Fin.snoc w y) t = markovJoint W (frontBelief W P.dropLast w) f y t /
      (∑ t', markovJoint W (frontBelief W P.dropLast w) f y t') := by
  change ((∑ s : Operational.Word S (n+1), prefixJoint W P (Fin.snoc s t) (Fin.snoc w y)) /
    policyOutputMass W P (Fin.snoc w y)) = _
  rw [prefixFront_snoc_markov W hW P w y f hf t, blockOutput_snoc_markov W hW P w y f hf]
  exact mul_div_mul_left _ _ (policyOutputMass_pos W hW P.dropLast w).ne'

def processPolicy (P : Process X Y) (x : X) {I : Type} (f : X → S → S → I)
    (n : ℕ) : Policy S I Y n where
  encode i s w := f (P.endpoint x (List.ofFn w)) (s ⟨i.val, by omega⟩)
    (s ⟨i.val+1, by omega⟩)

omit [Fintype S] in
@[simp] theorem processPolicy_dropLast (P : Process X Y) (x : X) {I : Type}
    (f : X → S → S → I) (n : ℕ) :
    (processPolicy P x f (n+1)).dropLast = processPolicy P x f n := rfl

omit [Fintype S] in
theorem processPolicy_last (P : Process X Y) (x : X) {I : Type}
    (f : X → S → S → I) {n : ℕ} (s : Operational.Word S (n+1))
    (t : S) (w : Operational.Word Y n) :
    (processPolicy P x f (n+1)).encode (Fin.last n) (Fin.snoc s t) w =
      f (P.endpoint x (List.ofFn w)) (s (Fin.last n)) t := by
  let st : Operational.Word S (n+2) := Fin.snoc s t
  change f (P.endpoint x (List.ofFn w)) (st (Fin.last n).castSucc)
    (st (Fin.last (n+1))) = _
  unfold st
  rw [Fin.snoc_castSucc, Fin.snoc_last]

theorem Process.endpoint_append (P : Process X Y) (x : X) (v w : List Y) :
    P.endpoint x (v ++ w) = P.endpoint (P.endpoint x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons y v ih => simpa only [List.cons_append, Process.endpoint] using ih (P.next x y)

omit [Fintype Y] in
theorem ofFn_snoc {n : ℕ} (w : Operational.Word Y n) (y : Y) :
    List.ofFn (Fin.snoc w y) = List.ofFn w ++ [y] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem Process.pathLaw_snoc (P : Process X Y) (x : X) {n : ℕ}
    (w : Operational.Word Y n) (y : Y) :
    P.pathLaw x (Fin.snoc w y) = P.pathLaw x w *
      P.probability (P.endpoint x (List.ofFn w)) y := by
  simp only [Process.pathLaw, ofFn_snoc, Process.weight_append, Process.weight, mul_one]

theorem processPolicy_matches {I : Type} (W : StateChannel S I Y) (hW : W.fullSupport)
    (P : Process X Y) (x : X) (f : X → S → S → I) (belief : X → S → ℝ)
    (hinit : belief x = W.prior.prob)
    (hprob : ∀ a y, P.probability a y = ∑ t, markovJoint W (belief a) (f a) y t)
    (hnext : ∀ a y t, belief (P.next a y) t = markovJoint W (belief a) (f a) y t /
      ∑ t', markovJoint W (belief a) (f a) y t')
    {n : ℕ} (w : Operational.Word Y n) :
    policyOutputMass W (processPolicy P x f n) w = P.pathLaw x w ∧
    frontBelief W (processPolicy P x f n) w = belief (P.endpoint x (List.ofFn w)) := by
  induction n with
  | zero =>
    constructor
    · have hmass := policyOutputMass_sum W (processPolicy P x f 0)
      rw [show (Finset.univ : Finset (Operational.Word Y 0)) = {w} by
        ext v
        simpa only [Finset.mem_univ, Finset.mem_singleton, true_iff] using
          (Subsingleton.elim v w), Finset.sum_singleton] at hmass
      simpa [Process.pathLaw, Process.weight] using hmass
    · simpa only [List.ofFn_zero, Process.endpoint, hinit] using
        frontBelief_zero W (processPolicy P x f 0) w
  | succ n ih =>
    obtain ⟨⟨y,w⟩, rfl⟩ :=
      (Fin.snocEquiv (fun _ : Fin (n+1) => Y)).surjective w
    let wy : Operational.Word Y (n+1) := Fin.snoc w y
    change policyOutputMass W (processPolicy P x f (n+1)) wy = P.pathLaw x wy ∧
      frontBelief W (processPolicy P x f (n+1)) wy = belief (P.endpoint x (List.ofFn wy))
    unfold wy
    let a := P.endpoint x (List.ofFn w)
    have hf (s : Operational.Word S (n+1)) (t : S) := processPolicy_last P x f s t w
    constructor
    · rw [blockOutput_snoc_markov W hW _ w y (f a) hf,
        processPolicy_dropLast, (ih w).1, (ih w).2, P.pathLaw_snoc, hprob]
    · funext t
      rw [frontBelief_snoc_markov W hW _ w y (f a) hf,
        processPolicy_dropLast, (ih w).2, ofFn_snoc,
        P.endpoint_append]
      exact (hnext a y t).symm

end FeedbackGain.Achievability
