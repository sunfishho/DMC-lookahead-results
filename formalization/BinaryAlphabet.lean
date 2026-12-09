import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! The prefix code in Rote §3.1 for replacing four letters by two.
    The binary symbols `true` and `false` represent `a` and `b`. -/

namespace Rote

def encodeLetter (i : Fin 4) : List Bool :=
  ![[false], [true, false], [true, true, false], [true, true, true]] i

def decodeFrom (phase : Fin 3) : List Bool → List (Fin 4)
  | [] => []
  | false :: w => ⟨phase.val, by omega⟩ :: decodeFrom 0 w
  | true :: w =>
    if h : phase.val < 2 then decodeFrom ⟨phase.val + 1, by omega⟩ w
    else 3 :: decodeFrom 0 w

def decode := decodeFrom 0

theorem decode_encodeLetter_append (i : Fin 4) (w : List Bool) :
    decode (encodeLetter i ++ w) = i :: decode w := by
  fin_cases i <;> rfl

theorem decode_encode (w : List (Fin 4)) :
    decode (w.flatMap encodeLetter) = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons, decode_encodeLetter_append, ih]

def applyDecoded {X : Type} (step : Fin 4 → X → X) (x : X) (phase : Fin 3) :
    List Bool → X
  | [] => x
  | false :: w => applyDecoded step (step ⟨phase.val, by omega⟩ x) 0 w
  | true :: w =>
    if h : phase.val < 2 then applyDecoded step x ⟨phase.val + 1, by omega⟩ w
    else applyDecoded step (step 3 x) 0 w

theorem applyDecoded_eq_foldl {X : Type} (step : Fin 4 → X → X)
    (x : X) (phase : Fin 3) (w : List Bool) :
    applyDecoded step x phase w = (decodeFrom phase w).foldl (fun x i => step i x) x := by
  induction w generalizing phase x with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [applyDecoded, decodeFrom, ih]
    · by_cases h : phase.val < 2 <;> simp [applyDecoded, decodeFrom, h, ih]

open scoped Matrix

variable {d : ℕ}

abbrev Tail (d : ℕ) := Fin d → ℚ
abbrev SplitState (d : ℕ) := ℚ × Tail d
abbrev BinaryState (d : ℕ) := ℚ × (Fin 3 → Tail d)

/-- Row action of a matrix whose first row is the first unit vector. -/
def splitStep (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (i : Fin 4) (x : SplitState d) : SplitState d :=
  (x.1 + dotProduct (x.2) (c i), x.2 ᵥ* A i)

def embedPhase (phase : Fin 3) (x : SplitState d) : BinaryState d :=
  (x.1, fun j => if j = phase then x.2 else 0)

/-- Block action on one shared coordinate and three copies of the remaining
coordinates. The shared coordinate is the score when the readout is the first
unit vector. -/
def binaryStep (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (b : Bool) (x : BinaryState d) : BinaryState d :=
  if b then
    (x.1 + dotProduct (x.2 2) (c 3), ![x.2 2 ᵥ* A 3, x.2 0, x.2 1])
  else
    (x.1 + (dotProduct (x.2 0) (c 0) + dotProduct (x.2 1) (c 1) +
      dotProduct (x.2 2) (c 2)),
      ![(x.2 0 ᵥ* A 0) + (x.2 1 ᵥ* A 1) + (x.2 2 ᵥ* A 2), 0, 0])

theorem binaryStep_false (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (phase : Fin 3) (x : SplitState d) :
    binaryStep c A false (embedPhase phase x) =
      embedPhase 0 (splitStep c A ⟨phase.val, by omega⟩ x) := by
  apply Prod.ext
  · fin_cases phase <;> simp [binaryStep, embedPhase, splitStep]
  · funext j
    fin_cases phase <;> fin_cases j <;> simp [binaryStep, embedPhase, splitStep]

theorem binaryStep_true (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (phase : Fin 3) (x : SplitState d) :
    binaryStep c A true (embedPhase phase x) =
      if h : phase.val < 2 then embedPhase ⟨phase.val + 1, by omega⟩ x
      else embedPhase 0 (splitStep c A 3 x) := by
  fin_cases phase <;> norm_num <;>
    apply Prod.ext
  all_goals simp [binaryStep, embedPhase, splitStep]
  all_goals funext j; fin_cases j <;> simp

theorem binary_run_score (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (w : List Bool) (phase : Fin 3) (x : SplitState d) :
    (w.foldl (fun st b => binaryStep c A b st) (embedPhase phase x)).1 =
      ((decodeFrom phase w).foldl (fun st i => splitStep c A i st) x).1 := by
  induction w generalizing phase x with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [decodeFrom, binaryStep_false, ih]
    · by_cases h : phase.val < 2 <;> simp [decodeFrom, binaryStep_true, h, ih]

theorem binary_positive_word_iff (c : Fin 4 → Tail d)
    (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ) (x : SplitState d) (hx : x.1 ≤ 0) :
    (∃ w : List Bool, w ≠ [] ∧
      0 < (w.foldl (fun st b => binaryStep c A b st) (embedPhase 0 x)).1) ↔
    (∃ w : List (Fin 4), w ≠ [] ∧
      0 < (w.foldl (fun st i => splitStep c A i st) x).1) := by
  constructor
  · rintro ⟨w, _, hw⟩
    rw [binary_run_score] at hw
    refine ⟨decode w, ?_, hw⟩
    intro h
    change decodeFrom 0 w = [] at h
    rw [h, List.foldl_nil] at hw
    exact (not_lt_of_ge hx) hw
  · rintro ⟨w, hn, hw⟩
    refine ⟨w.flatMap encodeLetter, ?_, ?_⟩
    · intro h
      apply hn
      rw [← decode_encode w, h]
      rfl
    · rw [binary_run_score]
      change 0 < ((decode (w.flatMap encodeLetter)).foldl
        (fun st i => splitStep c A i st) x).1
      rwa [decode_encode]

end Rote
