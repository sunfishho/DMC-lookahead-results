import RestrictedPCPSource
import TagHalting
import Mathlib.Computability.Halting

/-! Halting hard instances whose distinguished first tile has unequal sides. -/

namespace Rote.RestrictedPCP

theorem compileSource_computable {m k : ℕ} (H : Section2Halting.HaltingMachine m k) :
    Computable (compileSource H) :=
  fromClosingTable_primrec.to_comp.comp
    (tableOfList_primrec.to_comp.comp (Pcp5Lean.PCP5Problem.fixed_pairs_computable H))

theorem halting_reduces :
    ∃ f : Nat.Partrec.Code → Instance, Computable f ∧
      (∀ c, (f c).1.1 ≠ (f c).1.2) ∧
      ∀ c, (c.eval 0).Dom ↔ Solvable (f c) := by
  obtain ⟨m, k, H, input, hinput, hsource⟩ :=
    Pcp5Lean.PCP5Problem.exists_computable_source_halting_family
  exact ⟨compileSource H ∘ input, (compileSource_computable H).comp hinput,
    fun c => compileSource_unequal H (input c),
    fun c => (hsource c).trans (compileSource_iff H (input c))⟩

theorem solvable_not_computable : ¬ ComputablePred Solvable := by
  intro h
  obtain ⟨f, hf, _, hc⟩ := halting_reduces
  exact ComputablePred.halting_problem 0 (h.computable_of_manyOneReducible ⟨f, hf, hc⟩)

end Rote.RestrictedPCP
