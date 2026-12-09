import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Exact rational channel table in the manuscript. State and output labels
    are represented by their positions in the two displayed alphabets. -/

namespace FeedbackGain

abbrev State := Fin 21
abbrev Input := Bool ⊕ State
abbrev Output := Fin 6

def stateLabel : State → ℚ :=
  ![-12,-11,-10,-9,-8,-7,-6,-4,-3,0,1,2,3,4,5,6,7,8,9,12,13]

def Q : Output → ℚ := ![1/16,3/16,1/4,1/4,1/16,3/16]
def eps : ℚ := (1/2)^60

def integerRatios (j s b₁ b₂ z : ℚ) : Output → ℚ :=
  let correction := eps^3 * (58-j^2)/8
  let remaining := 1 - eps^2*j - (b₁+3*b₂)/4 + eps^4*j*(20/21+z)
  ![1 + eps^2*j + b₁, 1 + eps^2*j + b₂,
    3/2 + eps*s + correction + eps^4*j*(1/21-z),
    1/2 - eps*s - correction - eps^4*j, remaining, remaining]

def baselineRatios (sign : ℚ) : Output → ℚ :=
  ![1+sign*(1/2+58*eps^3), 1+sign/2, 1, 1,
    1-sign*(1/2+58*eps^3), 1-sign/2]

def transition (B : Fin 2 → Matrix State State ℚ) (x : Input) (s : State) (y : Output) : ℚ :=
  Q y * match x with
  | .inl b => baselineRatios (if b then 1 else -1) y
  | .inr j => integerRatios (stateLabel j) (stateLabel s) (B 0 j s) (B 1 j s)
      (if stateLabel s = 0 then 1 else 0) y

theorem sum_transition (B : Fin 2 → Matrix State State ℚ) (x : Input) (s : State) :
    ∑ y, transition B x s y = 1 := by
  cases x with
  | inl b => cases b <;> norm_num [transition, Q, baselineRatios, Fin.sum_univ_succ] <;> ring
  | inr j => simp [transition, Q, integerRatios, Fin.sum_univ_succ]; ring

theorem state_moments :
    (∑ s : State, stateLabel s) = 0 ∧
    (∑ s : State, stateLabel s ^ 2) = 21 * 58 ∧
    (∑ s : State, stateLabel s ^ 3) = 0 := by
  norm_num [stateLabel, Fin.sum_univ_succ]

theorem integer_ratio_bounds (j s b₁ b₂ z : ℚ)
    (hj : |j| ≤ 13) (hs : |s| ≤ 13)
    (hb₁ : |b₁| ≤ eps^4) (hb₂ : |b₂| ≤ eps^4)
    (hz : z = 0 ∨ z = 1) (y : Output) :
    1/3 ≤ integerRatios j s b₁ b₂ z y ∧ integerRatios j s b₁ b₂ z y ≤ 2 := by
  rw [abs_le] at hj hs hb₁ hb₂
  have hjlo : 0 ≤ 13+j := by linarith [hj.1]
  have hjhi : 0 ≤ 13-j := by linarith [hj.2]
  have hj2 : j^2 ≤ 169 := by nlinarith [mul_nonneg hjhi hjlo]
  rcases hz with rfl | rfl <;> fin_cases y <;>
    norm_num [integerRatios, eps] at * <;> constructor <;>
    linarith [hj.1, hj.2, hs.1, hs.2, hb₁.1, hb₁.2, hb₂.1, hb₂.2, sq_nonneg j]

theorem transition_positive (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (x : Input) (s : State) (y : Output) :
    0 < transition B x s y := by
  have hstate (s : State) : |stateLabel s| ≤ 13 := by
    fin_cases s <;> norm_num [stateLabel]
  have hQ : 0 < Q y := by fin_cases y <;> norm_num [Q]
  unfold transition
  apply mul_pos hQ
  cases x with
  | inl b => cases b <;> fin_cases y <;> norm_num [baselineRatios, eps]
  | inr j =>
    have hz : (if stateLabel s = 0 then (1 : ℚ) else 0) = 0 ∨
        (if stateLabel s = 0 then (1 : ℚ) else 0) = 1 := by split <;> simp
    exact lt_of_lt_of_le (by norm_num)
      (integer_ratio_bounds _ _ _ _ _ (hstate j) (hstate s) (hB 0 j s) (hB 1 j s) hz y).1

theorem Q_pos (y : Output) : 0 < Q y := by
  fin_cases y <;> norm_num [Q]

theorem stateLabel_abs_le (s : State) : |stateLabel s| ≤ 13 := by
  fin_cases s <;> norm_num [stateLabel]

theorem transition_bounds (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (x : Input) (s : State) (y : Output) :
    Q y / 3 ≤ transition B x s y ∧ transition B x s y ≤ 2 * Q y := by
  suffices h : ∃ r : ℚ, transition B x s y = Q y * r ∧ 1/3 ≤ r ∧ r ≤ 2 by
    obtain ⟨r, rfl', hl, hu⟩ := h
    rw [rfl']
    constructor
    · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl (Q_pos y).le
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left hu (Q_pos y).le
  cases x with
  | inl b =>
    refine ⟨baselineRatios (if b then 1 else -1) y, rfl, ?_⟩
    cases b <;> fin_cases y <;> norm_num [baselineRatios, eps]
  | inr j =>
    refine ⟨_, rfl, ?_⟩
    exact integer_ratio_bounds _ _ _ _ _ (stateLabel_abs_le j) (stateLabel_abs_le s)
      (hB 0 j s) (hB 1 j s) (by split <;> simp) y

open scoped Matrix

def matrixOutput (i : Fin 2) : Output := ⟨i.val, by omega⟩

def uniformState : State → ℚ := fun _ => 1/21

def posteriorNumerator (B : Fin 2 → Matrix State State ℚ)
    (p : State → ℚ) (y : Output) (t : State) : ℚ :=
  (∑ s, p s * transition B (.inr t) s y) / 21

theorem matrix_posteriorNumerator (B : Fin 2 → Matrix State State ℚ)
    (p : State → ℚ) (hp : ∑ s, p s = 1)
    (hrow : ∀ i t, ∑ s, B i t s = 0) (i : Fin 2) (t : State) :
    posteriorNumerator B p (matrixOutput i) t =
      Q (matrixOutput i) / 21 *
        (1 + eps^2 * stateLabel t + (B i *ᵥ (p - uniformState)) t) := by
  have ht (s : State) : transition B (.inr t) s (matrixOutput i) =
      Q (matrixOutput i) * (1 + eps^2 * stateLabel t + B i t s) := by
    fin_cases i <;> rfl
  have hb : (B i *ᵥ (p - uniformState)) t = ∑ s, B i t s * p s := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, uniformState, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, zero_mul, sub_zero]
  rw [hb]
  simp only [posteriorNumerator, ht]
  have he : (∑ s, p s * (Q (matrixOutput i) * (1 + eps^2 * stateLabel t + B i t s))) =
      ∑ s, (p s * (Q (matrixOutput i) * (1 + eps^2 * stateLabel t)) +
        Q (matrixOutput i) * (B i t s * p s)) := by
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul]
  ring

theorem readout_posteriorNumerator (B : Fin 2 → Matrix State State ℚ)
    (p : State → ℚ) (hp : ∑ s, p s = 1) (t : State) :
    posteriorNumerator B p 2 t =
      (3/2 + eps * (∑ s, p s * stateLabel s) + eps^3 * (58 - stateLabel t ^ 2)/8 +
        eps^4 * stateLabel t * (1/21 - p 9))/84 := by
  have hzero (s : State) : stateLabel s = 0 ↔ s = 9 := by
    fin_cases s <;> decide
  have hind : (∑ s, p s * (if stateLabel s = 0 then (1 : ℚ) else 0)) = p 9 := by
    simp [hzero]
  let j := stateLabel t
  let c : ℚ := 3/2 + eps^3 * (58-j^2)/8 + eps^4*j*(1/21)
  have ht (s : State) : p s * transition B (.inr t) s 2 =
      (p s * c + eps * (p s * stateLabel s) -
        (eps^4*j) * (p s * (if stateLabel s = 0 then 1 else 0)))/4 := by
    by_cases h : stateLabel s = 0 <;>
      simp [transition, Q, integerRatios, c, j, h] <;> ring
  simp only [posteriorNumerator, ht, div_eq_mul_inv,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, one_mul, hind]
  unfold c j
  ring

end FeedbackGain
