import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The six-dimensional rational word encoding in Rote, Theorem 1(c),
    §§2.1–2.3. A binary symbol is represented by the decimal pair 11 or 12. -/

namespace Rote

open scoped Matrix

def digit (b : Bool) : ℚ := if b then 12 else 11

def value : List Bool → ℚ
  | [] => 0
  | b :: w => (digit b + value w) / 100

def scale (w : List Bool) : ℚ := (1 / 100 : ℚ) ^ w.length

theorem scale_pos (w : List Bool) : 0 < scale w := by
  unfold scale
  positivity

theorem scale_le_one (w : List Bool) : scale w ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

@[simp] theorem scale_cons (b : Bool) (w : List Bool) :
    scale (b :: w) = scale w / 100 := by simp [scale, pow_succ, div_eq_mul_inv]

theorem scale_append (v w : List Bool) : scale (v ++ w) = scale v * scale w := by
  simp [scale, pow_add]

theorem value_append (v w : List Bool) :
    value (v ++ w) = value v + scale v * value w := by
  induction v with
  | nil => simp [value, scale]
  | cons b v ih => simp [value, ih]; ring

theorem value_bounds (w : List Bool) : 0 ≤ value w ∧ value w ≤ 1/8 := by
  induction w with
  | nil => norm_num [value]
  | cons b w ih =>
    cases b <;> simp [value, digit] <;> constructor <;> linarith [ih.1, ih.2]

theorem separation (v w : List Bool) (ne : v ≠ w) :
    (11/100 : ℚ) * scale v ≤ |value v - value w| := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact (ne rfl).elim
    | cons b w =>
      rw [abs_of_nonpos (by simpa [value] using (value_bounds (b :: w)).1)]
      cases b <;> simp [value, digit, scale] <;> linarith [(value_bounds w).1]
  | cons b v ih =>
    have hs := scale_le_one v
    have hv := value_bounds v
    cases w with
    | nil =>
      rw [abs_of_nonneg (by simpa [value] using (value_bounds (b :: v)).1)]
      cases b <;> simp [value, digit] <;> linarith [hv.1]
    | cons c w =>
      by_cases hb : b = c
      · subst c
        have he : value (b :: v) - value (b :: w) =
            (value v - value w) / 100 := by simp [value]; ring
        rw [he, abs_div, scale_cons]
        norm_num [abs_of_pos] at *
        linarith [ih w ne]
      · have hw := value_bounds w
        cases b <;> cases c <;> simp_all only [not_true_eq_false, Bool.false_eq_true,
          Bool.true_eq_false, not_false_eq_true]
        all_goals
          simp only [value, digit, Bool.false_eq_true, ↓reduceIte, scale_cons]
          first
          | rw [abs_of_nonpos (by linarith [hv.2, hw.1])]
            linarith [hv.2, hw.1]
          | rw [abs_of_nonneg (by linarith [hv.1, hw.2])]
            linarith [hv.1, hw.2]

def encoding (x a y b : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     x, a, 0, 0, 0, 0;
     x^2 + (1-a^2)/99, 2*a*x, a^2, 0, 0, 0;
     y, 0, 0, b, 0, 0;
     (99/105)*y^2, 0, 0, (198/105)*b*y, b^2, 0;
     x*y, a*y, 0, b*x, 0, a*b]

theorem encoding_mul (x a y b X A Y B : ℚ) :
    encoding x a y b * encoding X A Y B =
      encoding (x+a*X) (a*A) (y+b*Y) (b*B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [encoding, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def wordMatrix (v w : List Bool) := encoding (value v) (scale v) (value w) (scale w)

theorem wordMatrix_append (v w V W : List Bool) :
    wordMatrix v w * wordMatrix V W = wordMatrix (v ++ V) (w ++ W) := by
  simp only [wordMatrix, encoding_mul, value_append, scale_append]

def initial : Fin 6 → ℚ := ![1/99, 0, -1, 0, -105/99, 2]

theorem score (v w : List Bool) :
    (initial ᵥ* wordMatrix v w) 0 = scale v ^ 2 / 99 - (value v - value w)^2 := by
  simp [initial, wordMatrix, encoding, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  ring

theorem score_pos_iff (v w : List Bool) : 0 < (initial ᵥ* wordMatrix v w) 0 ↔ v = w := by
  rw [score]
  constructor
  · intro hp
    by_contra h
    have hs := separation v w h
    have h₀ := scale_pos v
    have h₁ : ((11/100 : ℚ) * scale v)^2 ≤ |value v-value w|^2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_abs] at h₁
    nlinarith [sq_pos_of_pos h₀]
  · rintro rfl
    have h := scale_pos v
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    positivity

abbrev Domino := List Bool × List Bool

def dominoMatrix (d : Domino) : Matrix (Fin 6) (Fin 6) ℚ := wordMatrix d.1 d.2

theorem domino_product (ds : List Domino) :
    (ds.map dominoMatrix).prod =
      wordMatrix (ds.flatMap Prod.fst) (ds.flatMap Prod.snd) := by
  induction ds with
  | nil =>
    change (1 : Matrix (Fin 6) (Fin 6) ℚ) = wordMatrix [] []
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.one_apply, wordMatrix, encoding, value, scale]
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.flatMap_cons, dominoMatrix,
      wordMatrix_append]

theorem domino_product_pos_iff (ds : List Domino) :
    0 < (initial ᵥ* (ds.map dominoMatrix).prod) 0 ↔
      ds.flatMap Prod.fst = ds.flatMap Prod.snd := by
  rw [domino_product, score_pos_iff]

theorem pcp_iff_positive_product (tiles : Fin k → Domino) :
    (∃ is : List (Fin k), is ≠ [] ∧
      (is.map tiles).flatMap Prod.fst = (is.map tiles).flatMap Prod.snd) ↔
    (∃ is : List (Fin k), is ≠ [] ∧
      0 < (initial ᵥ* (is.map (dominoMatrix ∘ tiles)).prod) 0) := by
  simp only [← List.map_map, domino_product_pos_iff]

end Rote
