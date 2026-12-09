import Mathlib.Computability.Reduce

/-! The PCP reversal used in Rote's Theorem 1(c). The original closing tile
becomes the designated first tile and is removed from the remaining alphabet. -/

namespace Rote.RestrictedPCP

abbrev Domino := List Bool × List Bool
abbrev Instance := Domino × (Fin 4 → Domino)

def Match (ds : List Domino) : Prop :=
  ds.flatMap Prod.fst = ds.flatMap Prod.snd

def Solvable (p : Instance) : Prop :=
  ∃ w : List (Fin 4), Match (p.1 :: w.map p.2)

def ClosingSolution (tiles : Fin 5 → Domino) : Prop :=
  ∃ w : List (Fin 4), Match (w.map (fun i => tiles i.castSucc) ++ [tiles 4])

def reverseDomino (d : Domino) : Domino := (d.1.reverse, d.2.reverse)

def fromClosingTable (tiles : Fin 5 → Domino) : Instance :=
  (reverseDomino (tiles 4), fun i => reverseDomino (tiles i.castSucc))

theorem flatMap_reverse_map {α β : Type} (f : α → List β) (xs : List α) :
    xs.reverse.flatMap (fun x => (f x).reverse) = (xs.flatMap f).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.reverse_cons, ih]

theorem match_reverse (ds : List Domino) :
    Match (ds.reverse.map reverseDomino) ↔ Match ds := by
  simp only [Match, List.flatMap_map, reverseDomino,
    flatMap_reverse_map, List.reverse_inj]

theorem closing_iff_solvable (tiles : Fin 5 → Domino) :
    ClosingSolution tiles ↔ Solvable (fromClosingTable tiles) := by
  have h (w : List (Fin 4)) :
      (w.map (fun i => tiles i.castSucc) ++ [tiles 4]).reverse.map reverseDomino =
        (fromClosingTable tiles).1 :: w.reverse.map (fromClosingTable tiles).2 := by
    simp [fromClosingTable, List.reverse_append, List.map_reverse, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.reverse, ?_⟩
    rw [← h]
    exact (match_reverse _).2 hw
  · rintro ⟨w, hw⟩
    refine ⟨w.reverse, (match_reverse _).1 ?_⟩
    rw [h, List.reverse_reverse]
    exact hw

theorem reverseDomino_primrec : Primrec reverseDomino :=
  (Primrec.list_reverse.comp Primrec.fst).pair (Primrec.list_reverse.comp Primrec.snd)

private theorem primrec_fin_function {α β : Type} [Primcodable α] [Primcodable β]
    {n : ℕ} {f : α → Fin n → β} (h : ∀ i, Primrec (fun a => f a i)) :
    Primrec f := by
  exact (Primrec.vector_get'.comp (Primrec.vector_ofFn h)).of_eq fun a => by
    funext i
    simp

theorem fromClosingTable_primrec : Primrec fromClosingTable := by
  refine (reverseDomino_primrec.comp ?_).pair ?_
  · exact Primrec.fin_app.comp Primrec.id (Primrec.const 4)
  · apply primrec_fin_function
    intro i
    exact reverseDomino_primrec.comp
      (Primrec.fin_app.comp Primrec.id (Primrec.const i.castSucc))

/-- Total conversion of the five listed pairs, with a default on malformed
lists. The source reduction always produces all five entries. -/
def tableOfList (pairs : List Domino) : Fin 5 → Domino :=
  fun i => pairs.getD i.val ([], [])

@[simp] theorem tableOfList_ofFn (tiles : Fin 5 → Domino) :
    tableOfList (List.ofFn tiles) = tiles := by
  funext i
  simp only [tableOfList, List.getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some]

theorem tableOfList_primrec : Primrec tableOfList := by
  apply primrec_fin_function
  intro i
  exact (Primrec.list_getD ([], [])).comp Primrec.id (Primrec.const i.val)

theorem undecidable_of_closing_family {α : Type} [Primcodable α]
    (source : α → Prop) (hard : ¬ ComputablePred source)
    (compile : α → List Domino) (hc : Computable compile)
    (correct : ∀ x, source x ↔ ClosingSolution (tableOfList (compile x))) :
    ¬ ComputablePred Solvable := by
  intro h
  apply hard
  exact h.computable_of_manyOneReducible
    ⟨fun x => fromClosingTable (tableOfList (compile x)),
      fromClosingTable_primrec.to_comp.comp (tableOfList_primrec.to_comp.comp hc),
      fun x => (correct x).trans (closing_iff_solvable _)⟩

end Rote.RestrictedPCP
