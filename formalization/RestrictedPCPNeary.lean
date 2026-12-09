import RestrictedPCP
import Pcp5Lean.Basic

/-! Refine Halava's checked Neary reduction by exhibiting a witness in which
the closing tile occurs exactly once. This is the form Rote uses after reversal.
The upstream library is Vesa Halava, DOI 10.5281/zenodo.24778217. -/

namespace Rote.RestrictedPCP

open Pcp5Lean
open Pcp5Lean.Letter

private theorem no_closing_deletion (w : List Letter) : Tile.F ∉ w.map deleteTile := by
  simp only [List.mem_map, not_exists]
  intro a
  cases a <;> simp [deleteTile]

private theorem simulation_group (β L : ℕ) (U : List Letter) (hβ : 2 ≤ β)
    (x : List Letter) {w' : List Letter} (step : Step β U (x ++ [b]) w') :
    ∃ x' ts, w' = x' ++ [b] ∧ Tile.F ∉ ts ∧
      top β L U ts ++ clean β x' = clean β x ++ bottom β L U ts := by
  obtain ⟨a, rest, he, hl, hw'⟩ := step
  cases x with
  | nil =>
    simp at hl
    omega
  | cons letter xs =>
    let tail := (xs ++ [b]).drop (β - 1)
    let removed := (xs ++ [b]).take (β - 1)
    have ha : a = letter := (List.cons.inj he).1.symm
    subst a
    have hr : β - 1 ≤ (xs ++ [b]).length := by
      simp only [List.cons_append, List.length_cons] at hl
      omega
    have hl' : removed.length + 1 = β := by
      simp only [removed, List.length_take, Nat.min_eq_left hr]
      omega
    have hw : w' = (tail ++ productionPrefix U letter) ++ [b] := by
      rw [hw', production_eq]
      change (letter :: (xs ++ [b])).drop β ++ (productionPrefix U letter ++ [b]) = _
      rw [List.drop_cons (by omega : 0 < β)]
      rw [List.append_assoc]
    refine ⟨tail ++ productionPrefix U letter, ruleTile letter :: removed.map deleteTile, hw, ?_, ?_⟩
    · have hd := no_closing_deletion removed
      cases letter <;> simp [ruleTile, hd]
    · exact step_identity_general β L U letter xs removed tail hl'
        (List.take_append_drop _ _).symm

theorem closing_once_of_reachable (β L : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hsize : β - 1 ≤ U.length) (halt : Reachable β U [b]) :
    ∃ ts : List Tile, Tile.F ∉ ts ∧ Solution β L U (ts ++ [.F]) := by
  have build {w : List Letter} (run : Reachable β U w) :
      ∃ x ts, w = x ++ [b] ∧ Tile.F ∉ ts ∧
        bottom β L U ts = top β L U ts ++ clean β x := by
    induction run with
    | initial =>
      let d := U.take (β - 1)
      let tail := U.drop (β - 1)
      have hdl : d.length + 1 = β := by
        simp only [d, List.length_take, Nat.min_eq_left hsize]
        omega
      have hid := initialization_identity β L d tail hdl
      rw [List.take_append_drop] at hid
      refine ⟨tail, .A :: d.map deleteTile, ?_, ?_, hid.symm⟩
      · simp [initial, tail, List.drop_append, Nat.sub_eq_zero_of_le hsize]
      · simp [no_closing_deletion]
    | next _ step ih =>
      obtain ⟨x, ts, rfl, hn, hb⟩ := ih
      obtain ⟨x', us, hw, hNu, hword⟩ := simulation_group β L U hβ x step
      refine ⟨x', ts ++ us, hw, by simp [hn, hNu], ?_⟩
      rw [bottom_append, top_append, hb, List.append_assoc, ← hword, List.append_assoc]
  obtain ⟨x, ts, hx, hn, hb⟩ := build halt
  have : x = [] := by
    apply List.length_eq_zero_iff.mp
    have hlen := congrArg List.length hx
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  subst x
  refine ⟨ts, hn, by simp, ?_⟩
  rw [top_append, bottom_append, hb, List.append_assoc]
  simpa only [top, bottom, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    congrArg (top β L U ts ++ ·) (closing_identity β L U)

def nonClosingTile (i : Fin 4) : Tile :=
  ![Tile.A, Tile.Bplus, Tile.Bminus, Tile.Cminus] i

private theorem map_nonClosingTile (ts : List Tile) (h : Tile.F ∉ ts) :
    ∃ w : List (Fin 4), ts = w.map nonClosingTile := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    have ht : t ≠ .F := fun e => h (by simp [e])
    obtain ⟨w, he⟩ := ih (fun hm => h (List.mem_cons_of_mem _ hm))
    cases t
    · exact ⟨0 :: w, congrArg (Tile.A :: ·) he⟩
    · exact ⟨1 :: w, congrArg (Tile.Bplus :: ·) he⟩
    · exact ⟨2 :: w, congrArg (Tile.Bminus :: ·) he⟩
    · exact ⟨3 :: w, congrArg (Tile.Cminus :: ·) he⟩
    · exact (ht rfl).elim

def nearyTable (β L : ℕ) (U : List Letter) : Fin 5 → Domino :=
  fun i =>
    let t := i.lastCases .F nonClosingTile
    (upper β L U t, lower β L U t)

theorem reversed_neary_start_unequal (β L : ℕ) (U : List Letter) :
    (fromClosingTable (nearyTable β L U)).1.1 ≠
      (fromClosingTable (nearyTable β L U)).1.2 := by
  intro h
  have hh := congrArg List.length h
  change (reverseDomino (upper β L U .F, lower β L U .F)).1.length =
    (reverseDomino (upper β L U .F, lower β L U .F)).2.length at hh
  simp [reverseDomino, upper, lower] at hh

private theorem neary_match (β L : ℕ) (U : List Letter) (w : List (Fin 4)) :
    Match (w.map (fun i => nearyTable β L U i.castSucc) ++ [nearyTable β L U 4]) ↔
      Solution β L U (w.map nonClosingTile ++ [.F]) := by
  have hpair (i : Fin 4) :
      nearyTable β L U i.castSucc = (upper β L U (nonClosingTile i), lower β L U (nonClosingTile i)) := by
    simp [nearyTable]
  have hlast : nearyTable β L U 4 = (upper β L U .F, lower β L U .F) := rfl
  simp [Match, Solution, top, bottom, hpair, hlast, List.flatMap_map]

theorem neary_closing_iff_reachable (β s : ℕ) (U : List Letter)
    (hβ : 2 ≤ β) (hs : s ≡ 1 [MOD β - 1]) (hlen : (U ++ [b]).length = s * β)
    (hsize : β - 1 ≤ U.length) :
    ClosingSolution (nearyTable β ((U ++ [b]).length + 99) U) ↔ Reachable β U [b] := by
  constructor
  · rintro ⟨w, hw⟩
    exact solution_implies_halt β s U hβ hs hlen hsize ((neary_match _ _ _ _).1 hw)
  · intro hh
    obtain ⟨ts, hn, hsol⟩ := closing_once_of_reachable β _ U hβ hsize hh
    obtain ⟨w, he⟩ := map_nonClosingTile ts hn
    rw [he] at hsol
    exact ⟨w, (neary_match _ _ _ _).2 hsol⟩

end Rote.RestrictedPCP
