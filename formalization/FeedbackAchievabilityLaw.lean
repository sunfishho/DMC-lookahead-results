import FeedbackAchievability
import Operational
import OperationalKL

/-! The total one-use divergence equals the divergence of the output
word. The reference is the product of the one-use reference distribution. -/

namespace FeedbackGain.Achievability

open scoped BigOperators
open Operational

variable {X Y : Type} [Fintype Y]

noncomputable def Process.pathLaw (P : Process X Y) (x : X) {n : ℕ} (w : Operational.Word Y n) : ℝ :=
  P.weight x (List.ofFn w)

noncomputable def productLaw (q : Y → ℝ) {n : ℕ} (w : Operational.Word Y n) : ℝ :=
  ∏ i, q (w i)

theorem sum_words_cons {n : ℕ} (f : Operational.Word Y (n+1) → ℝ) :
    (∑ w, f w) = ∑ y : Y, ∑ w : Operational.Word Y n, f (Fin.cons y w) := by
  classical
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y)) f, Fintype.sum_prod_type]
  rfl

@[simp] theorem Process.pathLaw_cons (P : Process X Y) (x : X)
    {n : ℕ} (y : Y) (w : Operational.Word Y n) :
    P.pathLaw x (Fin.cons y w) = P.probability x y * P.pathLaw (P.next x y) w := by
  simp [Process.pathLaw, List.ofFn_succ, Process.weight]

omit [Fintype Y] in
@[simp] theorem productLaw_cons (q : Y → ℝ) {n : ℕ} (y : Y) (w : Operational.Word Y n) :
    productLaw q (Fin.cons y w) = q y * productLaw q w := by
  simp [productLaw, Fin.prod_univ_succ]

theorem Process.pathLaw_mass (P : Process X Y) (x : X) (n : ℕ) :
    ∑ w : Operational.Word Y n, P.pathLaw x w = 1 := by
  induction n generalizing x with
  | zero =>
    letI : Unique (Operational.Word Y 0) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    simp [Process.pathLaw, Process.weight]
  | succ n ih =>
    rw [sum_words_cons]
    simp_rw [Process.pathLaw_cons, ← Finset.mul_sum, ih, mul_one, P.mass]

theorem Process.pathLaw_positive (P : Process X Y) (h : ∀ x y, 0 < P.probability x y)
    (x : X) {n : ℕ} (w : Operational.Word Y n) : 0 < P.pathLaw x w := by
  induction n generalizing x with
  | zero => simp [Process.pathLaw, Process.weight]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, Process.pathLaw_cons]
    exact mul_pos (h _ _) (ih _ _)

omit [Fintype Y] in
theorem productLaw_positive {q : Y → ℝ} (hq : ∀ y, 0 < q y)
    {n : ℕ} (w : Operational.Word Y n) : 0 < productLaw q w :=
  Finset.prod_pos fun _ _ => hq _

theorem productLaw_mass (q : Y → ℝ) (hq : ∑ y, q y = 1) (n : ℕ) :
    ∑ w : Operational.Word Y n, productLaw q w = 1 := by
  induction n with
  | zero =>
    letI : Unique (Operational.Word Y 0) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    simp [productLaw]
  | succ n ih =>
    rw [sum_words_cons]
    simp_rw [productLaw_cons, ← Finset.mul_sum, ih, mul_one, hq]

theorem Process.finiteKL_pathLaw (P : Process X Y) (q : Y → ℝ) (hq : ∀ y, 0 < q y)
    (n : ℕ) (x : X) :
    finiteKL (P.pathLaw x (n := n)) (productLaw q (n := n)) =
      P.total (fun z => finiteKL (P.probability z) q) n x := by
  induction n generalizing x with
  | zero =>
    letI : Unique (Operational.Word Y 0) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    simp [finiteKL, Process.pathLaw, Process.weight, productLaw, Process.total]
  | succ n ih =>
    let p (y : Y) : Operational.Word Y n → ℝ := (P.pathLaw (P.next x y))
    let r : Operational.Word Y n → ℝ := productLaw q
    have heq :
        finiteKL (P.pathLaw x (n := n+1)) (productLaw q (n := n+1)) =
        finiteKL (fun yw : Y × Operational.Word Y n => P.probability x yw.1 * p yw.1 yw.2)
          (fun yw => q yw.1 * r yw.2) := by
      unfold finiteKL
      rw [sum_words_cons, Fintype.sum_prod_type]
      simp only [Process.pathLaw_cons, productLaw_cons, p, r]
    rw [heq, finiteKL_chain (P.probability x) q p (fun _ => r) hq
      (fun _ w => productLaw_positive hq w) (fun y => P.pathLaw_mass (P.next x y) n)]
    simp only [p, r, ih, Process.total, Process.average]

theorem Process.weight_append (P : Process X Y) (x : X) (v w : List Y) :
    P.weight x (v ++ w) = P.weight x v * P.weight (P.endpoint x v) w := by
  induction v generalizing x with
  | nil => simp [Process.weight, Process.endpoint]
  | cons y v ih => simp [Process.weight, Process.endpoint, ih, mul_assoc]

end FeedbackGain.Achievability
