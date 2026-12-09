import ComputableRat
import PrimrecFinSum
import RotePaddingComputable
import RoteAssembly

/-! Computability of the rational construction and transfer of undecidability
from restricted PCP. -/

namespace Rote

open scoped Matrix

theorem prim_value : Primrec value := by
  have h : Primrec (fun p : Bool × ℚ => (digit p.1 + p.2) / 100) :=
    Primrec.rat_div.comp (Primrec.rat_add.comp
      ((Primrec.dom_bool digit).comp Primrec.fst) Primrec.snd) (Primrec.const 100)
  apply (Primrec.list_foldr Primrec.id (Primrec.const 0) (h.comp₂ Primrec₂.right)).of_eq
  intro w
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [id_eq] at ih
    simp only [id_eq, List.foldr_cons, value, ih]

theorem prim_scale : Primrec scale := by
  have h : Primrec (fun p : Bool × ℚ => p.2 / 100) :=
    Primrec.rat_div.comp Primrec.snd (Primrec.const 100)
  apply (Primrec.list_foldr Primrec.id (Primrec.const 1) (h.comp₂ Primrec₂.right)).of_eq
  intro w
  induction w with
  | nil => simp [scale]
  | cons b w ih =>
    simp only [id_eq] at ih
    simp only [id_eq, List.foldr_cons, scale_cons, ih]

set_option maxHeartbeats 12000000 in
theorem prim_dominoMatrix (i j : Fin 6) : Primrec (fun d : Domino => dominoMatrix d i j) := by
  fin_cases i <;> fin_cases j <;> simp [dominoMatrix, wordMatrix, encoding, pow_two]
  all_goals repeat first
    | exact Primrec.const _
    | exact prim_value.comp Primrec.fst
    | exact prim_value.comp Primrec.snd
    | exact prim_scale.comp Primrec.fst
    | exact prim_scale.comp Primrec.snd
    | apply Primrec.rat_add.comp
    | apply Primrec.rat_sub.comp
    | apply Primrec.rat_mul.comp
    | apply Primrec.rat_div.comp
    | apply Primrec.rat_neg.comp

theorem prim_initial_mul (j : Fin 6) :
    Primrec (fun d : Domino => (initial ᵥ* dominoMatrix d) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact Primrec.fintype_sum_fixed Primrec.rat_add fun i =>
    Primrec.rat_mul.comp (Primrec.const (initial i)) (prim_dominoMatrix i j)

theorem prim_binary_matrices (b : Bool) (i j : Fin 16) :
    Primrec (fun p : RestrictedPCP.Instance => assembledMatrices p.2 b i j) := by
  change Primrec fun p : RestrictedPCP.Instance =>
    binaryMatrix (dominoColumn p.2) (dominoTail p.2) b j i
  have hc : ∀ k l, Primrec (fun p : RestrictedPCP.Instance => dominoColumn p.2 k l) := by
    intro k l
    exact (prim_dominoMatrix l.succ 0).comp
      (Primrec.fin_app.comp Primrec.snd (Primrec.const k))
  have hA : ∀ k u v, Primrec (fun p : RestrictedPCP.Instance => dominoTail p.2 k u v) := by
    intro k u v
    exact (prim_dominoMatrix u.succ v.succ).comp
      (Primrec.fin_app.comp Primrec.snd (Primrec.const k))
  exact Primrec.finTuple_iff.mp (Primrec.finTuple_iff.mp (prim_binaryMatrix hc hA b) j) i

theorem prim_binary_start (i : Fin 16) :
    Primrec (fun p : RestrictedPCP.Instance => binaryStart (forcedStart p.1) i) := by
  exact Primrec.finTuple_iff.mp
    (prim_binaryStart (z := fun p : RestrictedPCP.Instance => forcedStart p.1)
      ((prim_initial_mul 0).comp Primrec.fst)
      (fun k => (prim_initial_mul k.succ).comp Primrec.fst)) i

theorem prim_assembled : Primrec assembled := by
  refine Primrec.pair ?_ ?_
  · apply Primrec.finTuple_iff.mpr
    intro b
    apply Primrec.finTuple_iff.mpr
    intro i
    apply Primrec.finTuple_iff.mpr
    intro j
    exact prim_padMatrix Primrec.rat_add Primrec.rat_mul Primrec.rat_div Primrec.rat_neg
      Primrec.rat_abs prim_binary_matrices (letterBit b) i j
  · apply Primrec.finTuple_iff.mpr
    intro i
    exact prim_padStart Primrec.rat_add Primrec.rat_mul Primrec.rat_div Primrec.rat_neg
      Primrec.rat_abs prim_binary_start i

theorem prim_fromRestrictedPCP : Primrec fromRestrictedPCP :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst)) (Primrec.const constantYes) prim_assembled

theorem restrictedPCP_reduces_to_PFA18 : ManyOneReducible RestrictedPCP.Solvable PFAAccepts :=
  ⟨fromRestrictedPCP, prim_fromRestrictedPCP.to_comp, fromRestrictedPCP_correct⟩

/-- From restricted PCP undecidability, no computable decision procedure can
decide the strict threshold on positive stochastic 18-state inputs. -/
theorem undecidable_PFA18_of_restrictedPCP (hard : ¬ ComputablePred RestrictedPCP.Solvable) :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAccepts p)) → False := by
  intro decide hdec correct
  apply hard
  have h : Computable (fun p => decide (fromRestrictedPCP p)) :=
    hdec.comp prim_fromRestrictedPCP.to_comp
  exact ComputablePred.computable_iff.2 ⟨_, h, funext fun p => propext
    ((fromRestrictedPCP_correct p).trans (correct _ (fromRestrictedPCP_valid p)).symm)⟩

end Rote
