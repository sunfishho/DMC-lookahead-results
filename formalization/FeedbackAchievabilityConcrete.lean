import FeedbackAchievabilityPolicy
import FeedbackAchievabilityMarkov
import OperationalRational
import OperationalBlocks

/-! The stopped posterior process is induced by a legal feedback policy.
An additional state-independent input closes its last use. -/

namespace FeedbackGain.Achievability

open Operational
open scoped BigOperators

noncomputable section

set_option maxRecDepth 2048

def representedBelief (a : Option ValidBelief) : Belief :=
  (a.getD initialBelief).val

def representedTable : Option ValidBelief → InputTable :=
  choose continueHonest (fun _ => honest) (baseline true)

theorem markovJoint_cast (B : Matrices) (hB : MatrixConditions B) (p : Belief)
    (f : InputTable) (y : Output) (t : State) :
    markovJoint (operationalChannel B hB) (fun s => (p s : ℝ)) f y t =
      (joint B p f y t : ℝ) := by
  change (∑ s, (p s : ℝ) * (transition B (f s t) s y : ℝ)) * (uniformState t : ℝ) =
    (joint B p f y t : ℝ)
  unfold uniformState joint
  push_cast
  ring

theorem stopped_probability (B : Matrices) (hB : MatrixConditions B)
    (a : Option ValidBelief) (y : Output) :
    (stoppedHonest B hB).probability a y =
      (outputMass B (representedBelief a) (representedTable a) y : ℝ) := by
  cases a with
  | none => rfl
  | some p =>
    by_cases hp : continueHonest p
    · simp [stoppedHonest, stopped, choose, representedTable, representedBelief,
        hp, honestProcess]
    · simp [stoppedHonest, stopped, choose, representedTable, representedBelief,
        hp, baseline_outputMass B p.property, baseline_outputMass B uniform_isBelief]

theorem stopped_next (B : Matrices) (hB : MatrixConditions B)
    (a : Option ValidBelief) (y : Output) :
    representedBelief ((stoppedHonest B hB).next a y) =
      posterior B (representedBelief a) (representedTable a) y := by
  cases a with
  | none =>
    exact (baseline_posterior hB uniform_isBelief true y).symm
  | some p =>
    by_cases hp : continueHonest p
    · simp [stoppedHonest, stopped, choose, representedTable, representedBelief,
        hp, honestProcess]
    · simp [stoppedHonest, stopped, choose, representedTable, representedBelief,
        hp, baseline_posterior hB p.property, initialBelief]

noncomputable def profitablePolicy (B : Matrices) (hB : MatrixConditions B) (n : ℕ) :
    Policy State Input Output n :=
  processPolicy (stoppedHonest B hB) (some initialBelief) representedTable n

theorem profitablePolicy_law (B : Matrices) (hB : MatrixConditions B) {n : ℕ}
    (w : Operational.Word Output n) :
    policyOutputMass (operationalChannel B hB) (profitablePolicy B hB n) w =
      (stoppedHonest B hB).pathLaw (some initialBelief) w := by
  refine (processPolicy_matches (operationalChannel B hB) (operationalChannel_fullSupport B hB)
     (stoppedHonest B hB) (some initialBelief) representedTable
     (fun a s => (representedBelief a s : ℝ)) rfl ?_ ?_ w).1
  · intro a y
    simpa only [markovJoint_cast, ← Rat.cast_sum, outputMass] using stopped_probability B hB a y
  · intro a y t
    rw [stopped_next B hB a y]
    simp only [markovJoint_cast, posterior, outputMass, Rat.cast_div, Rat.cast_sum]

noncomputable def reference : Output → ℝ := fun y => (Q y : ℝ)

theorem reference_positive (y : Output) : 0 < reference y := by
  change 0 < (Q y : ℝ)
  exact_mod_cast Q_pos y

theorem reference_mass : ∑ y, reference y = 1 := by
  norm_num [reference, Q, Fin.sum_univ_succ]

theorem profitablePolicy_divergence (B : Matrices) (hB : MatrixConditions B)
    (w : FeedbackGain.Word) (hw : applyWord B w resetVector 9 < 0) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * (Real.log 2 * baselineRate) <
      finiteKL (policyOutputMass (operationalChannel B hB) (profitablePolicy B hB n))
        (productLaw reference) := by
  obtain ⟨n, hn, hp⟩ := stoppedHonest_above_baseline B hB w hw
  let H := stoppedHonest B hB
  let r := choose continueHonest (fun p : ValidBelief => outputDivergence B p.val honest)
    baselineRate
  have he (a : Option ValidBelief) : finiteKL (H.probability a) reference = Real.log 2 * r a := by
    unfold H r
    cases a with
    | none => exact baseline_divergence_nats uniform_isBelief true
    | some p =>
      by_cases hp : continueHonest p
      · simp only [stoppedHonest, stopped, choose, if_pos hp, honestProcess,
          finiteKL_eq_log_two_mul_relEntropy, outputDivergence]
        rfl
      · simp only [stoppedHonest, stopped, choose, if_neg hp]
        exact baseline_divergence_nats uniform_isBelief true
  refine ⟨n, hn, ?_⟩
  rw [show policyOutputMass (operationalChannel B hB) (profitablePolicy B hB n) =
      H.pathLaw (some initialBelief) from funext (profitablePolicy_law B hB),
    H.finiteKL_pathLaw reference reference_positive, funext he, H.total_mul]
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left hp hl

variable {S I Y : Type} [Fintype S] [Fintype Y]

def closeWith {n : ℕ} (P : Policy S I Y n) (b : I) : Policy S I Y (n+1) :=
  P.concat (Policy.constant b 1)

omit [Fintype S] [Fintype Y] in
@[simp] theorem closeWith_dropLast {n : ℕ} (P : Policy S I Y n) (b : I) :
    (closeWith P b).dropLast = P := by
  cases P
  simp [closeWith, Policy.dropLast, Policy.concat]

omit [Fintype S] [Fintype Y] in
theorem closeWith_closed {n : ℕ} (P : Policy S I Y n) (b : I) :
    (closeWith P b).closed := by
  intro i s u v y
  by_cases hi : i.val < n
  · have h : i.val+2 ≤ n+1 := by omega
    simp only [closeWith, Policy.inputAt, Policy.concat, hi, dite_true, prefix_snoc h]
  · simp [closeWith, Policy.inputAt, Policy.concat, hi, Policy.constant]

theorem closeWith_output {n : ℕ} (W : StateChannel S I Y) (hW : W.fullSupport)
    (P : Policy S I Y n) (b : I) (q : Y → ℝ) (hq : ∀ s y, (W.row b s).prob y = q y)
    (w : Operational.Word Y n) (y : Y) :
    policyOutputMass W (closeWith P b) (Fin.snoc w y) = policyOutputMass W P w * q y := by
  have he (s : Operational.Word S (n+1)) (t : S) :
      (closeWith P b).encode (Fin.last n) (Fin.snoc s t) w = (fun _ _ => b) (s (Fin.last n)) t := by
    simp [closeWith, Policy.concat, Policy.constant]
  rw [blockOutput_snoc_markov W hW _ w y (fun _ _ => b) he, closeWith_dropLast]
  simp only [markovJoint, hq, ← Finset.sum_mul, frontBelief_sum W hW P, one_mul]
  rw [← Finset.mul_sum, W.prior.sum_one, mul_one]

omit [Fintype Y] in
theorem productLaw_snoc {n : ℕ} (q : Y → ℝ) (w : Operational.Word Y n) (y : Y) :
    productLaw q (Fin.snoc w y) = productLaw q w * q y := by
  simp [productLaw, Fin.prod_univ_castSucc]

theorem finiteKL_closeWith {n : ℕ} (W : StateChannel S I Y) (hW : W.fullSupport)
    (P : Policy S I Y n) (b : I) (q ref : Y → ℝ)
    (hq : ∀ s y, (W.row b s).prob y = q y) (hqm : ∑ y, q y = 1) (hr : ∀ y, 0 < ref y) :
    finiteKL (policyOutputMass W (closeWith P b)) (productLaw ref) =
      finiteKL (policyOutputMass W P) (productLaw ref) + finiteKL q ref := by
  have heq :
      finiteKL (policyOutputMass W (closeWith P b)) (productLaw ref) =
      finiteKL (fun wy : Operational.Word Y n × Y => policyOutputMass W P wy.1 * q wy.2)
        (fun wy => productLaw ref wy.1 * ref wy.2) := by
    unfold finiteKL
    rw [sum_words_succ, Fintype.sum_prod_type]
    simp only [closeWith_output W hW P b q hq, productLaw_snoc]
  rw [heq, finiteKL_chain (policyOutputMass W P) (productLaw ref) (fun _ => q) (fun _ => ref)
    (productLaw_positive hr) (fun _ => hr) (fun _ => hqm), ← Finset.sum_mul,
    policyOutputMass_sum, one_mul]

theorem profitable_closed_policy (B : Matrices) (hB : MatrixConditions B)
    (w : FeedbackGain.Word) (hw : applyWord B w resetVector 9 < 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ P : Policy State Input Output n, P.closed ∧
      (n : ℝ) * (Real.log 2 * baselineRate) <
        finiteKL (policyOutputMass (operationalChannel B hB) P) (productLaw reference) := by
  obtain ⟨n, hn, hP⟩ := profitablePolicy_divergence B hB w hw
  let P := profitablePolicy B hB n
  let q (y : Output) : ℝ := outputMass B uniformState (baseline true) y
  let W := operationalChannel B hB
  have hq (s : State) (y : Output) : (W.row (.inl true) s).prob y = q y := by
    change (transition B (.inl true) s y : ℝ) =
      (outputMass B uniformState (baseline true) y : ℝ)
    rw [baseline_outputMass B uniform_isBelief]
    rfl
  have hqm : ∑ y, q y = 1 := by
    change (∑ y, (outputMass B uniformState (baseline true) y : ℝ)) = 1
    exact_mod_cast sum_outputMass (B := B) uniform_isBelief (baseline true)
  refine ⟨n+1, Nat.succ_pos n, closeWith P (.inl true), closeWith_closed P (.inl true), ?_⟩
  rw [finiteKL_closeWith W (operationalChannel_fullSupport B hB) P (.inl true) q reference
    hq hqm reference_positive]
  have hqD : finiteKL q reference = Real.log 2 * baselineRate :=
    baseline_divergence_nats uniform_isBelief true
  rw [hqD, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact add_lt_add_of_lt_of_le hP le_rfl

end
end FeedbackGain.Achievability
