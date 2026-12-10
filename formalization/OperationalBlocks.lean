import Operational
import Mathlib.Logic.Equiv.Fin.Basic

/-! A policy that ignores the state after its last use can be followed by
an independent block. -/

noncomputable section

namespace FeedbackGain.Operational

open Finset

variable {S X Y : Type} {n m : ℕ}

def sliceWord {α : Type} {a b total : ℕ} (h : a+b ≤ total)
    (w : Word α total) : Word α b :=
  fun i => w ⟨a + i.val, by omega⟩

def Policy.concat (P : Policy S X Y n) (R : Policy S X Y m) :
    Policy S X Y (n+m) :=
  ⟨fun i s y =>
    if h : i.val < n then P.encode ⟨i.val, h⟩ s y
    else
      let j : Fin m := ⟨i.val - n, by omega⟩
      R.encode j (sliceWord (a := n) (by dsimp [j]; omega) s)
        (sliceWord (a := n) (by dsimp [j]; omega) y)⟩

/-- Every input ignores the auxiliary state at position `n`, after the
first `n` states used by the channel. -/
def Policy.closed (P : Policy S X Y n) : Prop :=
  ∀ (i : Fin n) (s : Word S n) (t t' : S) (y : Word Y n),
    P.inputAt i (Fin.snoc s t) y = P.inputAt i (Fin.snoc s t') y

/-- Only the final input can see the auxiliary state. -/
theorem Policy.closed_iff_last (P : Policy S X Y (n + 1)) :
    P.closed ↔ ∀ (s : Word S (n + 1)) (t t' : S) (y : Word Y (n + 1)),
      P.inputAt (Fin.last n) (Fin.snoc s t) y =
        P.inputAt (Fin.last n) (Fin.snoc s t') y := by
  constructor
  · intro h
    exact h (Fin.last n)
  · intro h i s t t' y
    refine Fin.lastCases (h s t t' y) (fun j => ?_) i
    simp only [Policy.inputAt, Fin.val_castSucc]
    rw [prefix_snoc (show j.val + 2 ≤ n + 1 by omega),
      prefix_snoc (show j.val + 2 ≤ n + 1 by omega)]

theorem inputAt_concat_left (P : Policy S X Y n) (R : Policy S X Y m) (i : Fin n)
    (s : Word S n) (t : Word S (m+1)) (y : Word Y n) (z : Word Y m) :
    (P.concat R).inputAt (i.castAdd m) (Fin.append (m := n) (n := m+1) s t) (Fin.append y z) =
      P.inputAt i (Fin.snoc s (t 0)) y := by
  unfold Policy.inputAt Policy.concat
  simp only [show (i.castAdd m).val = i.val by rfl, i.isLt, dite_true]
  congr 1
  · have hs : takeWord (show n+1 ≤ n+m+1 by omega)
        (Fin.append (m := n) (n := m+1) s t) =
        Fin.snoc s (t 0) := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [takeWord, Fin.snoc_last]
        exact Fin.append_right s t (0 : Fin (m+1))
      · simp only [takeWord, Fin.snoc_castSucc]
        exact Fin.append_left s t k
    rw [← hs]
    rfl
  · funext k
    exact Fin.append_left y z (k.castLE (Nat.le_of_lt i.isLt))

theorem inputAt_concat_right (P : Policy S X Y n) (R : Policy S X Y m) (i : Fin m)
    (s : Word S n) (t : Word S (m+1)) (y : Word Y n) (z : Word Y m) :
    (P.concat R).inputAt (i.natAdd n) (Fin.append (m := n) (n := m+1) s t) (Fin.append y z) =
      R.inputAt i t z := by
  unfold Policy.inputAt Policy.concat
  have hn : ¬ n + i.val < n := by omega
  simp only [show (i.natAdd n).val = n+i.val by rfl, hn, dite_false]
  let j : Fin m := ⟨(i.natAdd n).val - n, by
    have h := i.isLt
    change n + i.val - n < m
    omega⟩
  have hi : j = i := by
    apply Fin.ext
    change n + i.val - n = i.val
    omega
  have hs : sliceWord (a := n) (b := j.val+2) (show n+(j.val+2) ≤ (i.natAdd n).val+2 by
      rw [hi]; rfl) (takeWord (show (i.natAdd n).val+2 ≤ n+m+1 by omega)
      (Fin.append (m := n) (n := m+1) s t)) =
      takeWord (show j.val+2 ≤ m+1 by omega) t := by
    funext k
    exact Fin.append_right s t (k.castLE (show j.val+2 ≤ m+1 from by omega))
  have hy : sliceWord (a := n) (b := j.val) (show n+j.val ≤ (i.natAdd n).val by rw [hi]; rfl)
      (takeWord (show (i.natAdd n).val ≤ n+m by omega) (Fin.append y z)) =
      takeWord (show j.val ≤ m by omega) z := by
    funext k
    exact Fin.append_right y z (k.castLE (Nat.le_of_lt j.isLt))
  change R.encode j _ _ = _
  rw [hs, hy]
  change R.inputAt j t z = R.inputAt i t z
  rw [hi]

theorem Policy.closed_concat (P : Policy S X Y n) (R : Policy S X Y m)
    (hP : P.closed) (hR : R.closed) : (P.concat R).closed := by
  intro i st t t' yz
  let s := ((Fin.appendEquiv n m).symm st).1
  let s' := ((Fin.appendEquiv n m).symm st).2
  let y := ((Fin.appendEquiv n m).symm yz).1
  let z := ((Fin.appendEquiv n m).symm yz).2
  have hst : Fin.append s s' = st := (Fin.appendEquiv n m).apply_symm_apply st
  have hyz : Fin.append y z = yz := (Fin.appendEquiv n m).apply_symm_apply yz
  have hs (t : S) : Fin.snoc st t =
      Fin.append (m := n) (n := m+1) s (Fin.snoc s' t) := by
    rw [← hst]
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last]
      change t = Fin.append (m := n) (n := m+1) s (Fin.snoc s' t) (Fin.last (n+m))
      rw [show Fin.last (n+m) = (Fin.last m).natAdd n from Fin.ext rfl,
        Fin.append_right, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · rw [Fin.append_left, show (Fin.castAdd m j).castSucc = j.castAdd (m+1) from Fin.ext rfl,
          Fin.append_left]
      · rw [Fin.append_right, show (j.natAdd n).castSucc = j.castSucc.natAdd n from Fin.ext rfl,
          Fin.append_right, Fin.snoc_castSucc]
  rw [hs t, hs t', ← hyz]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [inputAt_concat_left] using hP j s ((Fin.snoc s' t : Word S (m+1)) 0)
      ((Fin.snoc s' t' : Word S (m+1)) 0) y
  · simpa only [inputAt_concat_right] using hR j s' t t' z

theorem Policy.noFeedback_concat (P : Policy S X Y n) (R : Policy S X Y m)
    (hP : P.noFeedback) (hR : R.noFeedback) : (P.concat R).noFeedback := by
  intro i s y y'
  by_cases hi : i.val < n
  · simpa only [Policy.concat, hi, dite_true] using hP ⟨i.val, hi⟩ s y y'
  · simp only [Policy.concat, hi, dite_false]
    exact hR _ _ _ _

def Policy.constant (x : X) (n : ℕ) : Policy S X Y n := ⟨fun _ _ _ => x⟩

theorem Policy.constant_closed (x : X) (n : ℕ) :
    (Policy.constant (S := S) (Y := Y) x n).closed := fun _ _ _ _ _ => rfl

theorem Policy.constant_noFeedback (x : X) (n : ℕ) :
    (Policy.constant (S := S) (Y := Y) x n).noFeedback := fun _ _ _ _ => rfl

variable [Fintype S] [Fintype Y]

theorem pathMass_concat (W : StateChannel S X Y) (P : Policy S X Y n)
    (R : Policy S X Y m) (s : Word S n) (t : Word S (m+1)) (y : Word Y n) (z : Word Y m) :
    pathMass (policyStepLaw W (P.concat R) (Fin.append (m := n) (n := m+1) s t)) (Fin.append y z) =
      pathMass (policyStepLaw W P (Fin.snoc s (t 0))) y *
        pathMass (policyStepLaw W R t) z := by
  unfold pathMass
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    show (W.row ((P.concat R).inputAt (i.castAdd m) (Fin.append (m := n) (n := m+1) s t) (Fin.append y z))
      (Fin.append (m := n) (n := m+1) s t (i.castAdd m).castSucc)).prob (Fin.append y z (i.castAdd m)) = _
    rw [inputAt_concat_left, Fin.append_left]
    rw [show (i.castAdd m).castSucc = i.castAdd (m+1) from Fin.ext rfl, Fin.append_left]
    simp only [policyStepLaw, Policy.inputAt, Fin.snoc_castSucc]
  · apply Finset.prod_congr rfl
    intro i _
    show (W.row ((P.concat R).inputAt (i.natAdd n) (Fin.append (m := n) (n := m+1) s t) (Fin.append y z))
      (Fin.append (m := n) (n := m+1) s t (i.natAdd n).castSucc)).prob (Fin.append y z (i.natAdd n)) = _
    rw [inputAt_concat_right, Fin.append_right]
    rw [show (i.natAdd n).castSucc = i.castSucc.natAdd n from Fin.ext rfl, Fin.append_right]
    rfl

theorem pathMass_closed (W : StateChannel S X Y) (P : Policy S X Y n)
    (hP : P.closed) (s : Word S n) (t t' : S) (y : Word Y n) :
    pathMass (policyStepLaw W P (Fin.snoc s t)) y =
      pathMass (policyStepLaw W P (Fin.snoc s t')) y := by
  apply Finset.prod_congr rfl
  intro i _
  show (W.row (P.inputAt i (Fin.snoc s t) y) (Fin.snoc (α := fun _ => S) s t i.castSucc)).prob (y i) =
    (W.row (P.inputAt i (Fin.snoc s t') y) (Fin.snoc (α := fun _ => S) s t' i.castSucc)).prob (y i)
  rw [hP i s t t' y, Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem iidMass_append {α : Type} [Fintype α] (d : Distribution α)
    (s : Word α n) (t : Word α m) :
    iidMass d (Fin.append s t) = iidMass d s * iidMass d t := by
  simp only [iidMass, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem sum_words_add {α : Type} [Fintype α] (f : Word α (n+m) → ℝ) :
    (∑ a, f a) = ∑ s : Word α n, ∑ t : Word α m, f (Fin.append s t) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv n m) f, Fintype.sum_prod_type]
  rfl

theorem policyOutputMass_closed (W : StateChannel S X Y) (P : Policy S X Y n)
    (hP : P.closed) (t : S) (y : Word Y n) :
    policyOutputMass W P y = ∑ s : Word S n,
      iidMass W.prior s * pathMass (policyStepLaw W P (Fin.snoc s t)) y := by
  unfold policyOutputMass
  rw [sum_words_succ]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [show ∀ t' : S, iidMass W.prior (Fin.snoc s t') =
    iidMass W.prior s * W.prior.prob t' by
      intro t'; simp [iidMass, Fin.prod_univ_castSucc]]
  simp_rw [fun t' : S => pathMass_closed W P hP s t' t y]
  simp_rw [mul_comm (iidMass W.prior s) _, mul_assoc,
    ← Finset.sum_mul, Distribution.sum_one, one_mul]
  ring

theorem policyOutputMass_concat (W : StateChannel S X Y) (P : Policy S X Y n)
    (R : Policy S X Y m) (hP : P.closed) (dummy : S) (y : Word Y n) (z : Word Y m) :
    policyOutputMass W (P.concat R) (Fin.append y z) =
      policyOutputMass W P y * policyOutputMass W R z := by
  rw [policyOutputMass_closed W P hP dummy]
  unfold policyOutputMass
  refine (sum_words_add (fun st : Word S (n+(m+1)) =>
    iidMass W.prior st * pathMass (policyStepLaw W (P.concat R) st) (Fin.append y z))).trans ?_
  have hc (s : Word S n) (t : Word S (m+1)) :
      pathMass (policyStepLaw W P (Fin.snoc s (t 0))) y =
        pathMass (policyStepLaw W P (Fin.snoc s dummy)) y :=
    pathMass_closed W P hP s (t 0) dummy y
  simp_rw [iidMass_append, pathMass_concat, hc]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

end FeedbackGain.Operational
