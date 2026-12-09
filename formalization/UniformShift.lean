import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The uniform shift in the weighted-automaton to PFA conversion.
    Matrices act on column vectors, with the letters applied in list order. -/

namespace Rote

open scoped Matrix

variable {n : ℕ}

def mass (x : Fin n → ℚ) : ℚ := ∑ i, x i

def shiftMatrix (r : ℚ) (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun i j => 1/(n : ℚ) + r * A i j

def shiftVector (c : ℚ) (x : Fin n → ℚ) : Fin n → ℚ :=
  fun i => 1/(n : ℚ) + c * x i

def run {α : Type} (A : α → Matrix (Fin n) (Fin n) ℚ) :
    List α → (Fin n → ℚ) → Fin n → ℚ
  | [], x => x
  | i :: w, x => run A w (A i *ᵥ x)

theorem mass_shiftVector (hn : n ≠ 0) (c : ℚ) (x : Fin n → ℚ)
    (hx : mass x = 0) : mass (shiftVector c x) = 1 := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp [mass, shiftVector, Finset.sum_add_distrib, ← Finset.mul_sum, mass] at hx ⊢
  rw [hx]
  field_simp
  ring

theorem shiftMatrix_mulVec (hn : n ≠ 0) (r c : ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hx : mass x = 0) :
    shiftMatrix r A *ᵥ shiftVector c x = shiftVector (r*c) (A *ᵥ x) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  funext i
  simp only [Matrix.mulVec, dotProduct, shiftMatrix, shiftVector]
  calc
    (∑ j, (1 / (n : ℚ) + r * A i j) * (1 / (n : ℚ) + c * x j)) =
        ∑ j, ((1 / (n : ℚ))^2 + (c / n) * x j +
          (r / n) * A i j + (r*c) * (A i j * x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 1 / (n : ℚ) + r*c * (∑ j, A i j * x j) := by
      unfold mass at hx
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx, hrow,
        mul_zero, add_zero]
      field_simp

theorem mass_mulVec_zero (A : Matrix (Fin n) (Fin n) ℚ)
    (hcol : ∀ j, ∑ i, A i j = 0) (x : Fin n → ℚ) :
    mass (A *ᵥ x) = 0 := by
  simp only [mass, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hcol]

theorem shift_run {α : Type} (hn : n ≠ 0) (r c : ℚ)
    (A : α → Matrix (Fin n) (Fin n) ℚ)
    (hrow : ∀ a i, ∑ j, A a i j = 0) (hcol : ∀ a j, ∑ i, A a i j = 0)
    (w : List α) (x : Fin n → ℚ) (hx : mass x = 0) :
    run (shiftMatrix r ∘ A) w (shiftVector c x) =
      shiftVector (r^w.length*c) (run A w x) := by
  induction w generalizing x c with
  | nil => simp [run]
  | cons i w ih =>
    simp only [run, Function.comp_apply, shiftMatrix_mulVec hn r c (A i) x (hrow i) hx]
    rw [ih (r*c) (A i *ᵥ x) (mass_mulVec_zero (A i) (hcol i) x)]
    simp only [List.length_cons, pow_succ, mul_assoc]

theorem shift_threshold {α : Type} (hn : n ≠ 0) (r c : ℚ)
    (hr : 0 < r) (hc : 0 < c) (A : α → Matrix (Fin n) (Fin n) ℚ)
    (hrow : ∀ a i, ∑ j, A a i j = 0) (hcol : ∀ a j, ∑ i, A a i j = 0)
    (w : List α) (x : Fin n → ℚ) (hx : mass x = 0) (i : Fin n) :
    1/(n : ℚ) < run (shiftMatrix r ∘ A) w (shiftVector c x) i ↔ 0 < run A w x i := by
  rw [shift_run hn r c A hrow hcol w x hx]
  have hp : 0 < r^w.length*c := mul_pos (pow_pos hr _) hc
  simp [shiftVector, mul_pos_iff_of_pos_left hp]

theorem shiftMatrix_column_sum (hn : n ≠ 0) (r : ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcol : ∀ j, ∑ i, A i j = 0) (j : Fin n) :
    ∑ i, shiftMatrix r A i j = 1 := by
  exact mass_shiftVector hn r (fun i => A i j) (hcol j)

theorem shiftMatrix_pos (r : ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j, |r * A i j| < 1/(n : ℚ)) (i j : Fin n) :
    0 < shiftMatrix r A i j := by
  have h₀ := (abs_lt.mp (h i j)).1
  unfold shiftMatrix
  linarith

theorem shiftVector_pos (c : ℚ) (x : Fin n → ℚ)
    (h : ∀ i, |c * x i| < 1/(n : ℚ)) (i : Fin n) : 0 < shiftVector c x i := by
  have h₀ := (abs_lt.mp (h i)).1
  unfold shiftVector
  linarith

end Rote
