import RoteEncoding
import BinaryAlphabet

/-! The initial tile of the restricted PCP instance is absorbed into the start
vector. The remaining four tiles give the four matrices used by the binary
block construction. -/

namespace Rote

open scoped Matrix

def ForcedPCP (s : Domino) (tiles : Fin 4 → Domino) : Prop :=
  ∃ w : List (Fin 4), (s :: w.map tiles).flatMap Prod.fst =
    (s :: w.map tiles).flatMap Prod.snd

def splitVector (x : Fin 6 → ℚ) : SplitState 5 :=
  (x 0, fun i => x i.succ)

def forcedStart (s : Domino) : SplitState 5 :=
  splitVector (initial ᵥ* dominoMatrix s)

def dominoColumn (tiles : Fin 4 → Domino) (i : Fin 4) (k : Fin 5) : ℚ :=
  dominoMatrix (tiles i) k.succ 0

def dominoTail (tiles : Fin 4 → Domino) (i : Fin 4) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun j k => dominoMatrix (tiles i) j.succ k.succ

theorem domino_first_row (d : Domino) (j : Fin 6) :
    dominoMatrix d 0 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> rfl

theorem domino_splitStep (tiles : Fin 4 → Domino) (i : Fin 4) (x : Fin 6 → ℚ) :
    splitStep (dominoColumn tiles) (dominoTail tiles) i (splitVector x) =
      splitVector (x ᵥ* dominoMatrix (tiles i)) := by
  apply Prod.ext
  · simp [splitStep, splitVector, dominoColumn, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ (f := fun j => x j * dominoMatrix (tiles i) j 0),
      domino_first_row, Matrix.col]
  · funext k
    simp [splitStep, splitVector, dominoTail, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ (f := fun j => x j * dominoMatrix (tiles i) j k.succ),
      domino_first_row, Matrix.col]

theorem forced_fold_eq (tiles : Fin 4 → Domino) (w : List (Fin 4)) (x : Fin 6 → ℚ) :
    (w.foldl (fun st i => splitStep (dominoColumn tiles) (dominoTail tiles) i st)
      (splitVector x)) = splitVector (x ᵥ* (w.map (dominoMatrix ∘ tiles)).prod) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    simp [List.foldl, domino_splitStep, ih, Matrix.vecMul_vecMul]

theorem forcedStart_nonpos (s : Domino) (hs : s.1 ≠ s.2) : (forcedStart s).1 ≤ 0 :=
  le_of_not_gt fun h => hs ((score_pos_iff s.1 s.2).mp h)

theorem forced_prefix_iff (s : Domino) (tiles : Fin 4 → Domino) (w : List (Fin 4)) :
    0 < (w.foldl (fun st i => splitStep (dominoColumn tiles) (dominoTail tiles) i st)
      (forcedStart s)).1 ↔
    (s :: w.map tiles).flatMap Prod.fst = (s :: w.map tiles).flatMap Prod.snd := by
  rw [forcedStart, forced_fold_eq]
  simp only [splitVector, Matrix.vecMul_vecMul]
  simpa only [List.map_cons, List.prod_cons, List.map_map] using
    (domino_product_pos_iff (s :: w.map tiles))

theorem forcedPCP_iff_four (s : Domino) (tiles : Fin 4 → Domino) (hs : s.1 ≠ s.2) :
    ForcedPCP s tiles ↔
    ∃ w : List (Fin 4), w ≠ [] ∧
      0 < (w.foldl (fun st i => splitStep (dominoColumn tiles) (dominoTail tiles) i st)
        (forcedStart s)).1 := by
  constructor
  · rintro ⟨w, hw⟩
    have hp := (forced_prefix_iff s tiles w).mpr hw
    refine ⟨w, ?_, hp⟩
    rintro rfl
    exact (not_lt_of_ge (forcedStart_nonpos s hs)) hp
  · rintro ⟨w, _, hp⟩
    exact ⟨w, (forced_prefix_iff s tiles w).mp hp⟩

end Rote
