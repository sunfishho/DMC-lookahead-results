import UniformShift
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Two extra coordinates convert a rational weighted automaton to a
strictly positive stochastic automaton at cutpoint `1/(n+2)`.

We adjoin the negative of the total mass, then a zero coordinate. The
new matrix acts on this subspace exactly as the original matrix and
annihilates the constant vector. Adding the uniform matrix after
scaling makes every entry strictly positive. -/

namespace Rote

open scoped Matrix

variable {n : ℕ}

/-- The zero-mass representative of the original vector. -/
def padEmbed (x : Fin n → ℚ) : Fin (n+2) → ℚ :=
  Fin.addCases x ![-mass x, 0]

@[simp] theorem padEmbed_old (x : Fin n → ℚ) (i : Fin n) :
    padEmbed x (Fin.castAdd 2 i) = x i := by simp [padEmbed]

@[simp] theorem padEmbed_balance (x : Fin n → ℚ) :
    padEmbed x (Fin.natAdd n 0) = -mass x := by simp [padEmbed]

@[simp] theorem padEmbed_last (x : Fin n → ℚ) :
    padEmbed x (Fin.natAdd n 1) = 0 := by simp [padEmbed]

theorem padEmbed_mass (x : Fin n → ℚ) : mass (padEmbed x) = 0 := by
  simp [mass, Fin.sum_univ_add, Fin.sum_univ_two]

/-- The output under the original matrix of each basis vector of the
enlarged space. The last input coordinate is subtracted from all the
original coordinates so that the constant vector maps to zero. -/
def padColumn (A : Matrix (Fin n) (Fin n) ℚ) :
    Fin (n+2) → Fin n → ℚ :=
  Fin.addCases (fun j i => A i j) ![0, fun i => -(∑ j, A i j)]

/-- The original update extended to have zero row and column sums. -/
def padLinear (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℚ :=
  fun i j => padEmbed (padColumn A j) i

@[simp] theorem padColumn_old (A : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) (i : Fin n) :
    padColumn A (Fin.castAdd 2 j) i = A i j := by simp [padColumn]

@[simp] theorem padColumn_balance (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    padColumn A (Fin.natAdd n 0) i = 0 := by simp [padColumn]

@[simp] theorem padColumn_last (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    padColumn A (Fin.natAdd n 1) i = -(∑ j, A i j) := by simp [padColumn]

theorem padLinear_cols (A : Matrix (Fin n) (Fin n) ℚ) (j : Fin (n+2)) :
    ∑ i, padLinear A i j = 0 := padEmbed_mass _

theorem padLinear_rows (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin (n+2)) :
    ∑ j, padLinear A i j = 0 := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp [Fin.sum_univ_add, padLinear, Fin.sum_univ_two]
  · intro a
    fin_cases a
    · change ∑ j : Fin (n+2), padEmbed (padColumn A j) (Fin.natAdd n 0) = 0
      simp only [padEmbed_balance, mass, Fin.sum_univ_add, Fin.sum_univ_two,
        padColumn_old, padColumn_balance, padColumn_last]
      simp only [Finset.sum_neg_distrib, Finset.sum_const_zero, neg_zero, zero_add, neg_neg]
      have heq : (∑ j, ∑ k, A k j) = ∑ k, ∑ j, A k j := Finset.sum_comm
      rw [heq]
      simp
    · change ∑ j : Fin (n+2), padEmbed (padColumn A j) (Fin.natAdd n 1) = 0
      simp

theorem padLinear_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    padLinear A *ᵥ padEmbed x = padEmbed (A *ᵥ x) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, padLinear, Fin.sum_univ_two]
  · intro a
    fin_cases a
    · change (padLinear A *ᵥ padEmbed x) (Fin.natAdd n 0) =
        padEmbed (A *ᵥ x) (Fin.natAdd n 0)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, padLinear, Fin.sum_univ_two,
        mass, Finset.sum_neg_distrib, Finset.sum_mul]
      have heq : (∑ j, ∑ k, A k j * x j) = ∑ k, ∑ j, A k j * x j := Finset.sum_comm
      rw [heq]
    · change (padLinear A *ᵥ padEmbed x) (Fin.natAdd n 1) =
        padEmbed (A *ᵥ x) (Fin.natAdd n 1)
      simp [Matrix.mulVec, dotProduct, padLinear]

theorem padLinear_run {α : Type} (A : α → Matrix (Fin n) (Fin n) ℚ)
    (w : List α) (x : Fin n → ℚ) :
    run (padLinear ∘ A) w (padEmbed x) = padEmbed (run A w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [run, Function.comp_apply, padLinear_mulVec, ih]

/-- Sum of the absolute values of all enlarged-matrix entries. -/
def padMatrixBound (A : Bool → Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ b, ∑ i, ∑ j, |padLinear (A b) i j|

theorem padMatrixBound_entry (A : Bool → Matrix (Fin n) (Fin n) ℚ)
    (b : Bool) (i j : Fin (n+2)) :
    |padLinear (A b) i j| ≤ padMatrixBound A := by
  unfold padMatrixBound
  have hj : |padLinear (A b) i j| ≤ ∑ j', |padLinear (A b) i j'| :=
    Finset.single_le_sum (f := fun j' => |padLinear (A b) i j'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hi : (∑ j', |padLinear (A b) i j'|) ≤ ∑ i', ∑ j', |padLinear (A b) i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |padLinear (A b) i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hb : (∑ i', ∑ j', |padLinear (A b) i' j'|) ≤ ∑ b', ∑ i', ∑ j', |padLinear (A b') i' j'| :=
    Finset.single_le_sum (f := fun b' => ∑ i', ∑ j', |padLinear (A b') i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)
  exact hj.trans (hi.trans hb)

def padVectorBound (x : Fin n → ℚ) : ℚ := ∑ i, |padEmbed x i|

theorem padVectorBound_entry (x : Fin n → ℚ) (i : Fin (n+2)) :
    |padEmbed x i| ≤ padVectorBound x :=
  Finset.single_le_sum (f := fun i => |padEmbed x i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- A positive factor taking values of size at most `M` strictly below the
uniform coordinate. -/
def padShrink (n : ℕ) (M : ℚ) : ℚ := (1 / ((n + 2 : ℕ) : ℚ)) / (M+1)

theorem padShrink_pos (n : ℕ) {M : ℚ} (h : 0 ≤ M) :
    0 < padShrink n M := by unfold padShrink; positivity

theorem padShrink_small (n : ℕ) {M a : ℚ} (h : |a| ≤ M) :
    |padShrink n M * a| < 1 / ((n+2 : ℕ) : ℚ) := by
  have hM := le_trans (abs_nonneg a) h
  have hM1 : 0 < M + 1 := by linarith
  have hp := padShrink_pos n hM
  rw [abs_mul, abs_of_pos hp]
  calc
    padShrink n M * |a| ≤ padShrink n M * M := mul_le_mul_of_nonneg_left h hp.le
    _ < padShrink n M * (M + 1) := by gcongr; linarith
    _ = 1 / ((n+2 : ℕ) : ℚ) := by unfold padShrink; field_simp

def padMatrix (A : Bool → Matrix (Fin n) (Fin n) ℚ) (b : Bool) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℚ :=
  shiftMatrix (padShrink n (padMatrixBound A)) (padLinear (A b))

def padStart (x : Fin n → ℚ) : Fin (n+2) → ℚ :=
  shiftVector (padShrink n (padVectorBound x)) (padEmbed x)

theorem padMatrix_pos (A : Bool → Matrix (Fin n) (Fin n) ℚ)
    (b : Bool) (i j : Fin (n+2)) : 0 < padMatrix A b i j :=
  shiftMatrix_pos _ _ (fun i j => padShrink_small n (padMatrixBound_entry A b i j)) i j

theorem padMatrix_column_sum (A : Bool → Matrix (Fin n) (Fin n) ℚ)
    (b : Bool) (j : Fin (n+2)) : ∑ i, padMatrix A b i j = 1 :=
  shiftMatrix_column_sum (by omega) _ _ (padLinear_cols (A b)) j

theorem padStart_pos (x : Fin n → ℚ) (i : Fin (n+2)) : 0 < padStart x i :=
  shiftVector_pos _ _ (fun i => padShrink_small n (padVectorBound_entry x i)) i

theorem padStart_sum (x : Fin n → ℚ) : ∑ i, padStart x i = 1 :=
  mass_shiftVector (by omega) _ _ (padEmbed_mass x)

theorem pad_threshold (A : Bool → Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ)
    (w : List Bool) (i : Fin n) :
    1 / ((n+2 : ℕ) : ℚ) < run (padMatrix A) w (padStart x) (Fin.castAdd 2 i) ↔
      0 < run A w x i := by
  have hm : 0 ≤ padMatrixBound A := by
    exact Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : 0 ≤ padVectorBound x := Finset.sum_nonneg fun i _ => abs_nonneg _
  change 1 / ((n+2 : ℕ) : ℚ) <
      run (shiftMatrix (padShrink n (padMatrixBound A)) ∘ (padLinear ∘ A)) w
        (shiftVector (padShrink n (padVectorBound x)) (padEmbed x)) (Fin.castAdd 2 i) ↔ _
  rw [shift_threshold (by omega) _ _ (padShrink_pos n hm) (padShrink_pos n hv)
    (padLinear ∘ A) (fun b => padLinear_rows (A b)) (fun b => padLinear_cols (A b))
    w (padEmbed x) (padEmbed_mass x), padLinear_run, padEmbed_old]

end Rote
