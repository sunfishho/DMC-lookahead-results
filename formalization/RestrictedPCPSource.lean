import RestrictedPCPNeary
import Pcp5Lean.EndToEnd

/-! The computable Neary–Halava source compiler followed by Rote's reversal. -/

namespace Rote.RestrictedPCP

open Pcp5Lean Pcp5Lean.EndToEnd Pcp5Lean.Letter Section2Halting

def compileSource {m k : ℕ} (H : HaltingMachine m k) (input : List (Fin (k + 1))) :
    Instance :=
  fromClosingTable (tableOfList (pairs H input))

private theorem tableOfList_pairs {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    tableOfList (pairs H input) =
      nearyTable (10 * (program H).period) ((word H input ++ [b]).length + 99) (word H input) := by
  rw [pairs, tableOfList_ofFn]
  funext i
  fin_cases i <;> rfl

theorem compileSource_iff {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    sourceHalts H input ↔ Solvable (compileSource H input) := by
  have hp := padding_spec H input
  have hb := compiled_bounds (program H) (halt H) (seed H input).queue
    (padding H input) hp.1
  change 2 ≤ 10 * (program H).period ∧
    (word H input ++ [b]).length = padding H input * (10 * (program H).period) ∧
    10 * (program H).period - 1 ≤ (word H input).length at hb
  unfold compileSource
  rw [← closing_iff_solvable, tableOfList_pairs]
  exact (source_halts_iff_indexed_pcp H input).trans
    ((solution_iff_halt _ _ _ hb.1 hp.2 hb.2.1 hb.2.2).trans
      (neary_closing_iff_reachable _ _ _ hb.1 hp.2 hb.2.1 hb.2.2).symm)

theorem compileSource_unequal {m k : ℕ} (H : HaltingMachine m k)
    (input : List (Fin (k + 1))) :
    (compileSource H input).1.1 ≠ (compileSource H input).1.2 := by
  unfold compileSource
  rw [tableOfList_pairs]
  exact reversed_neary_start_unequal _ _ _

end Rote.RestrictedPCP
