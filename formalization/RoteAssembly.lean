import RotePCPMatrix
import RoteBinaryMatrix
import RotePadding
import RestrictedPCP

/-! The semantic reduction from restricted PCP to the 18-state PFA in Rote's
Theorem 1(c). -/

namespace Rote

open scoped Matrix

abbrev PFA18 := (Fin 2 → Fin 18 → Fin 18 → ℚ) × (Fin 18 → ℚ)

def PFAValid (p : PFA18) : Prop :=
  (∀ a i j, 0 < p.1 a i j) ∧ (∀ a j, ∑ i, p.1 a i j = 1) ∧
  (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i = 1

def PFAAccepts (p : PFA18) : Prop :=
  ∃ w : List (Fin 2), w ≠ [] ∧ 1/18 < run p.1 w p.2 0

def letterBit (i : Fin 2) : Bool := decide (i = 1)

def bitLetter (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] theorem bitLetter_letterBit (i : Fin 2) : bitLetter (letterBit i) = i := by
  fin_cases i <;> rfl

@[simp] theorem letterBit_bitLetter (b : Bool) : letterBit (bitLetter b) = b := by
  cases b <;> rfl

theorem run_map {α β : Type} (f : α → β) (A : β → Matrix (Fin n) (Fin n) ℚ)
    (w : List α) (x : Fin n → ℚ) : run (A ∘ f) w x = run A (w.map f) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (A (f a) *ᵥ x)

theorem run_transpose {α : Type} (A : α → Matrix (Fin n) (Fin n) ℚ)
    (w : List α) (x : Fin n → ℚ) :
    run (fun a => (A a).transpose) w x = x ᵥ* (w.map A).prod := by
  induction w generalizing x with
  | nil => simp [run]
  | cons a w ih =>
    simp only [run, List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
    rw [ih, Matrix.mulVec_transpose]

def assembledMatrices (tiles : Fin 4 → Domino) : Bool → Matrix (Fin 16) (Fin 16) ℚ :=
  fun b => (binaryMatrix (dominoColumn tiles) (dominoTail tiles) b).transpose

def assembled (p : RestrictedPCP.Instance) : PFA18 :=
  (padMatrix (assembledMatrices p.2) ∘ letterBit, padStart (binaryStart (forcedStart p.1)))

theorem assembled_valid (p : RestrictedPCP.Instance) : PFAValid (assembled p) :=
  ⟨fun a i j => padMatrix_pos _ (letterBit a) i j, fun a j => padMatrix_column_sum _ (letterBit a) j,
    padStart_pos _, padStart_sum _⟩

theorem assembled_word (p : RestrictedPCP.Instance) (w : List (Fin 2)) :
    1/18 < run (assembled p).1 w (assembled p).2 0 ↔
      0 < (binaryStart (forcedStart p.1) ᵥ*
        ((w.map letterBit).map (binaryMatrix (dominoColumn p.2) (dominoTail p.2))).prod) 0 := by
  change 1/18 < run (padMatrix (assembledMatrices p.2) ∘ letterBit) w
    (padStart (binaryStart (forcedStart p.1))) 0 ↔ _
  rw [run_map]
  have h := pad_threshold (assembledMatrices p.2) (binaryStart (forcedStart p.1))
    (w.map letterBit) (0 : Fin 16)
  change 1/18 < run (padMatrix (assembledMatrices p.2)) (w.map letterBit)
    (padStart (binaryStart (forcedStart p.1))) 0 ↔ _ at h
  rw [h]
  unfold assembledMatrices
  rw [run_transpose]

theorem assembled_accepts_iff (p : RestrictedPCP.Instance) (hs : p.1.1 ≠ p.1.2) :
    PFAAccepts (assembled p) ↔ RestrictedPCP.Solvable p := by
  rw [show RestrictedPCP.Solvable p = ForcedPCP p.1 p.2 from rfl,
    forcedPCP_iff_four p.1 p.2 hs,
    ← binary_matrix_positive_word_iff _ _ _ (forcedStart_nonpos p.1 hs)]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w.map letterBit, by simpa using hw, (assembled_word p w).mp h⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w.map bitLetter, by simpa using hw, (assembled_word p _).mpr ?_⟩
    simpa [List.map_map, Function.comp_def] using h

/-- If the starting tile already matches, output a fixed accepting PFA. -/
def constantStart : Fin 18 → ℚ := fun i => if i = 0 then 19/36 else 1/36

def constantYes : PFA18 := (fun _ i _ => constantStart i, constantStart)

theorem constantStart_sum : ∑ i, constantStart i = 1 := by
  norm_num [constantStart, Fin.sum_univ_succ]

theorem constantYes_valid : PFAValid constantYes := by
  refine ⟨fun _ i _ => ?_, fun _ _ => constantStart_sum, fun i => ?_, constantStart_sum⟩ <;>
    (change 0 < constantStart i; unfold constantStart; split <;> norm_num)

theorem constantYes_accepts : PFAAccepts constantYes := by
  refine ⟨[0], by simp, ?_⟩
  change 1/18 < ∑ j, constantStart 0 * constantStart j
  rw [← Finset.mul_sum, constantStart_sum, mul_one]
  norm_num [constantStart]

def fromRestrictedPCP (p : RestrictedPCP.Instance) : PFA18 :=
  if p.1.1 = p.1.2 then constantYes else assembled p

theorem fromRestrictedPCP_valid (p : RestrictedPCP.Instance) :
    PFAValid (fromRestrictedPCP p) := by
  unfold fromRestrictedPCP
  split
  · exact constantYes_valid
  · exact assembled_valid p

theorem fromRestrictedPCP_correct (p : RestrictedPCP.Instance) :
    RestrictedPCP.Solvable p ↔ PFAAccepts (fromRestrictedPCP p) := by
  unfold fromRestrictedPCP
  split
  · rename_i h
    exact ⟨fun _ => constantYes_accepts, fun _ => ⟨[], by simpa [RestrictedPCP.Match] using h⟩⟩
  · rename_i h
    exact (assembled_accepts_iff p h).symm

end Rote
