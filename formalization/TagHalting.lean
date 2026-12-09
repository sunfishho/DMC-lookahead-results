import Pcp5Lean.PCP5Unconditional

/-!
# A computable family of halting instances for the five-pair compiler

This separates out the source-machine construction used in Halava's
`encoded_solvable_not_computable`. The upstream proof is distributed under
CC BY 4.0 at <https://doi.org/10.5281/zenodo.24778217>.
-/

namespace Pcp5Lean.PCP5Problem

open Turing Section2Halting Pcp5Lean.EndToEnd

/-- A fixed finite source machine with a computable input for each partial
recursive code. This form lets the same compiler be used for a reduction
whose output must have a prescribed first tile. -/
theorem exists_computable_source_halting_family :
    ∃ (m k : ℕ) (H : HaltingMachine m k) (input : Nat.Partrec.Code → List (Fin (k + 1))),
      Computable input ∧ ∀ c, (c.eval 0).Dom ↔ sourceHalts H (input c) := by
  classical
  obtain ⟨universal, huniversal⟩ := exists_universal_supported_tm0
  letI : Inhabited PartrecToTM2.Λ' :=
    ⟨PartrecToTM2.trNormal universal PartrecToTM2.Cont'.halt⟩
  let M := TM1to0.tr (TM2to1.tr PartrecToTM2.tr)
  obtain ⟨support, hs⟩ := universal_tm0_finite_support universal
  letI : Inhabited {q // q ∈ support} := SupportedTM0.supportInhabited M support hs
  let M' := SupportedTM0.finiteMachine M support hs
  obtain ⟨m, k, H, input, hinput, hhalts⟩ := finite_tm0_to_source M'
  let compile : Nat.Partrec.Code → List UniversalAlphabet := fun c =>
    TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c])
  refine ⟨m, k, H, input ∘ compile, (hinput.comp universal_tm0_input_primrec).to_comp, ?_⟩
  intro c
  exact (huniversal c).symm.trans
    ((SupportedTM0.finiteMachine_eval_dom M support hs (compile c)).symm.trans
      (hhalts (compile c)).symm)

end Pcp5Lean.PCP5Problem
