import BinaryAlphabet
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two signed matrices realizing the binary block action in Rote §3.1.
The shared coordinate is indexed by `none`; the other coordinates carry
a phase and an index in the original tail. We then number these coordinates
so that the shared one is numbered zero. -/

namespace Rote

open scoped Matrix
open Finset

variable {d : ℕ}

abbrev BinaryIndex (d : ℕ) := Option (Fin 3 × Fin d)

def phaseLetter (j : Fin 3) : Fin 4 := ⟨j.val, by omega⟩

def rawBinaryPack (x : BinaryState d) : BinaryIndex d → ℚ
  | none => x.1
  | some (j, u) => x.2 j u

def rawBinaryMatrix (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (b : Bool) : Matrix (BinaryIndex d) (BinaryIndex d) ℚ
  | none, none => 1
  | none, some _ => 0
  | some (j, u), none =>
    if b then (if j = 2 then c 3 u else 0) else c (phaseLetter j) u
  | some (j, u), some (k, v) =>
    if b then
      if k = 0 then (if j = 2 then A 3 u v else 0)
      else if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 2) then (if u = v then 1 else 0) else 0
    else if k = 0 then A (phaseLetter j) u v else 0

theorem rawBinaryPack_mul (c : Fin 4 → Tail d)
    (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ) (b : Bool) (x : BinaryState d) :
    rawBinaryPack x ᵥ* rawBinaryMatrix c A b = rawBinaryPack (binaryStep c A b x) := by
  funext i
  cases i with
  | none =>
    cases b <;>
      simp [Matrix.vecMul, dotProduct, rawBinaryMatrix, rawBinaryPack, binaryStep,
        Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, phaseLetter]
  | some i =>
    rcases i with ⟨k, v⟩
    cases b <;> fin_cases k <;>
      simp [Matrix.vecMul, dotProduct, rawBinaryMatrix, rawBinaryPack, binaryStep,
        Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, phaseLetter, mul_ite]

def binaryIndexEquiv (d : ℕ) : BinaryIndex d ≃ Fin (1 + 3*d) :=
  (Equiv.optionCongr finProdFinEquiv).trans
    ((finSuccEquiv (3*d)).symm.trans (finCongr (Nat.add_comm (3*d) 1)))

@[simp] theorem binaryIndexEquiv_none (d : ℕ) : binaryIndexEquiv d none = 0 := by
  simp [binaryIndexEquiv]

@[simp] theorem binaryIndexEquiv_symm_zero (d : ℕ) : (binaryIndexEquiv d).symm 0 = none :=
  (binaryIndexEquiv d).injective (by simp)

def binaryPack (x : BinaryState d) : Fin (1 + 3*d) → ℚ :=
  rawBinaryPack x ∘ (binaryIndexEquiv d).symm

def binaryMatrix (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (b : Bool) : Matrix (Fin (1 + 3*d)) (Fin (1 + 3*d)) ℚ :=
  fun i j => rawBinaryMatrix c A b ((binaryIndexEquiv d).symm i) ((binaryIndexEquiv d).symm j)

theorem binaryPack_mul (c : Fin 4 → Tail d) (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ)
    (b : Bool) (x : BinaryState d) :
    binaryPack x ᵥ* binaryMatrix c A b = binaryPack (binaryStep c A b x) := by
  funext j
  let e := (binaryIndexEquiv d).symm
  calc
    _ = (rawBinaryPack x ᵥ* rawBinaryMatrix c A b) (e j) := by
      simp only [Matrix.vecMul, dotProduct]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [rawBinaryPack_mul]; rfl

def binaryStart (x : SplitState d) : Fin (1 + 3*d) → ℚ :=
  binaryPack (embedPhase 0 x)

@[simp] theorem binaryPack_zero (x : BinaryState d) : binaryPack x 0 = x.1 := by
  simp [binaryPack, rawBinaryPack]

theorem binaryPack_mul_product (c : Fin 4 → Tail d)
    (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ) (x : BinaryState d) (w : List Bool) :
    binaryPack x ᵥ* (w.map (binaryMatrix c A)).prod =
      binaryPack (w.foldl (fun st b => binaryStep c A b st) x) := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← Matrix.vecMul_vecMul, binaryPack_mul, ih]

theorem binary_matrix_positive_word_iff (c : Fin 4 → Tail d)
    (A : Fin 4 → Matrix (Fin d) (Fin d) ℚ) (x : SplitState d) (hx : x.1 ≤ 0) :
    (∃ w : List Bool, w ≠ [] ∧ 0 < (binaryStart x ᵥ* (w.map (binaryMatrix c A)).prod) 0) ↔
    (∃ w : List (Fin 4), w ≠ [] ∧ 0 < (w.foldl (fun st i => splitStep c A i st) x).1) := by
  simpa only [binaryStart, binaryPack_mul_product, binaryPack_zero] using
    binary_positive_word_iff c A x hx

private theorem prim_fin_construct {α β : Type*} [Primcodable α] [Primcodable β]
    {n : ℕ} {f : α → Fin n → β} (h : ∀ i, Primrec fun x => f x i) : Primrec f :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := Function.swap f)).mpr h).swap

theorem prim_binaryMatrix {α : Type*} [Primcodable α] [Primcodable ℚ]
    {c : α → Fin 4 → Tail d} {A : α → Fin 4 → Matrix (Fin d) (Fin d) ℚ}
    (hc : ∀ k u, Primrec fun x => c x k u)
    (hA : ∀ k u v, Primrec fun x => A x k u v) (b : Bool) :
    Primrec fun x i j => binaryMatrix (c x) (A x) b i j := by
  apply prim_fin_construct
  intro i
  apply prim_fin_construct
  intro j
  unfold binaryMatrix
  generalize (binaryIndexEquiv d).symm i = i'
  generalize (binaryIndexEquiv d).symm j = j'
  rcases i' with _ | ⟨k, u⟩ <;> rcases j' with _ | ⟨l, v⟩ <;> cases b
  all_goals simp only [rawBinaryMatrix, Bool.false_eq_true, if_false, if_true]
  all_goals (try split_ifs) <;> first | exact hc _ _ | exact hA _ _ _ | exact Primrec.const _

theorem prim_binaryStart {α : Type*} [Primcodable α] [Primcodable ℚ]
    {z : α → SplitState d} (h₀ : Primrec fun x => (z x).1)
    (h₁ : ∀ u, Primrec fun x => (z x).2 u) :
    Primrec fun x => binaryStart (z x) := by
  apply prim_fin_construct
  intro i
  unfold binaryStart binaryPack Function.comp
  generalize (binaryIndexEquiv d).symm i = j
  rcases j with _ | ⟨k, u⟩
  · exact h₀
  · simp only [rawBinaryPack, embedPhase]
    split_ifs
    · exact h₁ u
    · exact Primrec.const _

end Rote
