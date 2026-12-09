import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Basic

/-! Finite-outcome reward accounting for the feedback achievability proof.

A state of this process records a posterior distribution and whether the policy
has switched permanently to the baseline input. The potential is centered
at its value for the uniform initial posterior. -/

namespace FeedbackGain.Achievability

open Finset
open scoped BigOperators

variable {X Y : Type*} [Fintype Y]

structure Process (X Y : Type*) [Fintype Y] where
  probability : X → Y → ℝ
  next : X → Y → X
  nonneg : ∀ x y, 0 ≤ probability x y
  mass : ∀ x, ∑ y, probability x y = 1

namespace Process

variable (P : Process X Y)

noncomputable def average (f : X → ℝ) (x : X) : ℝ :=
  ∑ y, P.probability x y * f (P.next x y)

noncomputable def after (f : X → ℝ) : ℕ → X → ℝ
  | 0, x => f x
  | n + 1, x => P.average (after f n) x

noncomputable def total (r : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => r x + P.average (total r n) x

noncomputable def excess (r φ : X → ℝ) (C : ℝ) (x : X) : ℝ :=
  r x + P.average φ x - φ x - C

noncomputable def weight (x : X) : List Y → ℝ
  | [] => 1
  | y :: w => P.probability x y * weight (P.next x y) w

def endpoint (x : X) : List Y → X
  | [] => x
  | y :: w => endpoint (P.next x y) w

theorem average_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) :
    P.average f x ≤ P.average g x := by
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h (P.next x y)) (P.nonneg x y)

@[simp] theorem average_const (a : ℝ) (x : X) : P.average (fun _ => a) x = a := by
  simp [average, ← sum_mul, P.mass]

theorem after_nonneg (f : X → ℝ) (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : X) :
    0 ≤ P.after f n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact sum_nonneg fun y _ => mul_nonneg (P.nonneg x y) (ih (P.next x y))

theorem after_le_total (f : X → ℝ) (h : ∀ x, 0 ≤ f x) (n k : ℕ) (x : X) :
    P.after f n x ≤ P.total f (n+1+k) x := by
  have ht (m : ℕ) (z : X) : 0 ≤ P.total f m z := by
    induction m generalizing z with
    | zero => exact le_rfl
    | succ m ih => exact add_nonneg (h z) (sum_nonneg fun y _ =>
        mul_nonneg (P.nonneg z y) (ih (P.next z y)))
  induction n generalizing x with
  | zero =>
    have eqn : 0+1+k = k+1 := by omega
    rw [eqn]
    exact le_add_of_nonneg_right (sum_nonneg fun y _ =>
      mul_nonneg (P.nonneg x y) (ht k (P.next x y)))
  | succ n ih =>
    have eqn : n+1+1+k = (n+1+k)+1 := by omega
    rw [eqn]
    change P.average (P.after f n) x ≤ f x + P.average (P.total f (n+1+k)) x
    exact le_trans (P.average_mono (fun z => ih z) x) (le_add_of_nonneg_left (h x))

theorem path_contribution_le (f : X → ℝ) (h : ∀ x, 0 ≤ f x) (w : List Y) (x : X) :
    P.weight x w * f (P.endpoint x w) ≤ P.after f w.length x := by
  classical
  induction w generalizing x with
  | nil => simp [weight, endpoint, after]
  | cons y w ih =>
    change (P.probability x y * P.weight (P.next x y) w) *
      f (P.endpoint (P.next x y) w) ≤ P.average (P.after f w.length) x
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (P.next x y)) (P.nonneg x y)).trans ?_
    exact single_le_sum (fun z _ => mul_nonneg (P.nonneg x z)
      (P.after_nonneg f h _ _)) (mem_univ y)

theorem total_telescopes (r φ : X → ℝ) (C : ℝ) (n : ℕ) (x : X) :
    P.total r n x = (n : ℝ) * C + P.total (P.excess r φ C) n x +
      φ x - P.after φ n x := by
  induction n generalizing x with
  | zero => simp [total, after]
  | succ n ih =>
    have heq : P.average (P.total r n) x =
        (n : ℝ) * C + P.average (P.total (P.excess r φ C) n) x +
          P.average φ x - P.average (P.after φ n) x := by
      unfold average
      simp_rw [ih, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
        ← sum_mul, P.mass, one_mul]
    simp only [total, after, Nat.cast_succ, heq, excess]
    ring

theorem total_mul (r : X → ℝ) (c : ℝ) (n : ℕ) (x : X) :
    P.total (fun z => c * r z) n x = c * P.total r n x := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, average, ih, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun y _ => by ring

theorem after_le_geometric (φ : X → ℝ) (A : X → Prop) [DecidablePred A]
    (D ρ : ℝ) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hφ : ∀ x, φ x ≤ if A x then D else 0)
    (hs : ∀ x, P.average (fun z => if A z then (1 : ℝ) else 0) x ≤
      if A x then ρ else 0) (n : ℕ) (x : X) :
    P.after φ n x ≤ if A x then D * ρ^n else 0 := by
  classical
  induction n generalizing x with
  | zero => simpa [after] using hφ x
  | succ n ih =>
    have hm : ∀ z, P.after φ n z ≤ (D * ρ^n) * (if A z then 1 else 0) := by
      intro z
      simpa only [mul_ite, mul_one, mul_zero] using ih z
    change P.average (P.after φ n) x ≤ _
    refine (P.average_mono hm x).trans ?_
    have hf : P.average (fun z => (D * ρ^n) * (if A z then 1 else 0)) x =
        (D * ρ^n) * P.average (fun z => if A z then 1 else 0) x := by
      rw [average, average, mul_sum]
      exact sum_congr rfl fun z _ => by ring
    rw [hf]
    exact (mul_le_mul_of_nonneg_left (hs x) (mul_nonneg hD (pow_nonneg hρ n))).trans
      (by by_cases hx : A x <;> simp [hx, pow_succ, mul_assoc])

/-- A fixed positive-probability path with positive excess produces a block
above the baseline as soon as its terminal expected potential is small. -/
theorem exists_profitable_block (r φ : X → ℝ) (C : ℝ) (x : X)
    (A : X → Prop) [DecidablePred A] (D ρ : ℝ) (hD : 0 ≤ D)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hinit : φ x = 0) (hφ : ∀ z, φ z ≤ if A z then D else 0)
    (hs : ∀ z, P.average (fun z' => if A z' then (1 : ℝ) else 0) z ≤
      if A z then ρ else 0)
    (h : ∀ z, 0 ≤ P.excess r φ C z) (w : List Y)
    (hw : 0 < P.weight x w) (hg : 0 < P.excess r φ C (P.endpoint x w)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * C < P.total r n x := by
  let δ := P.weight x w * P.excess r φ C (P.endpoint x w)
  have hδ : 0 < δ := mul_pos hw hg
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by linarith : 0 < D+1)) hρ₁
  let n := w.length+1+k
  have hkn : k ≤ n := by dsimp [n]; omega
  have hpow : ρ^n ≤ ρ^k := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkn
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hρ k) (pow_le_one₀ hρ hρ₁.le)
  have hsmall : D * ρ^n < δ := calc
    _ ≤ (D+1) * ρ^n := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ _)
    _ ≤ (D+1) * ρ^k := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ < δ := by
      rw [lt_div_iff₀ (show 0 < D+1 by linarith)] at hk
      simpa [mul_comm] using hk
  have hterm : P.after φ n x ≤ D * ρ^n :=
    (P.after_le_geometric φ A D ρ hD hρ hφ hs n x).trans (by
      by_cases hx : A x <;> simp [hx, mul_nonneg hD (pow_nonneg hρ n)])
  have hlarge : δ ≤ P.total (P.excess r φ C) n x :=
    (P.path_contribution_le _ h w x).trans (P.after_le_total _ h w.length k x)
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  rw [P.total_telescopes r φ C n x, hinit]
  linarith

end Process
end FeedbackGain.Achievability
