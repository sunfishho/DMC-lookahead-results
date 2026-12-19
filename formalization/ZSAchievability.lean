import ZSChannel
import OperationalBaseline

/-! The state-blind one-use and feedback two-use codes for the binary ZS channel. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational
open scoped BigOperators

def onePolicy (b : Bool) : Policy Bool Bool Bool 1 := Policy.constant b 1

/-- The paper's first input reads `S₂` at state position `1`. Its second
input reads `Y₁` at output position `0`. -/
def pairPolicy (b : Bool) : Policy Bool Bool Bool 2 :=
  ⟨fun i s y =>
    if h : i.val = 0 then Bool.xor (s ⟨1, by omega⟩) b
    else Bool.xor (y ⟨0, by omega⟩) b⟩

theorem pairPolicy_closed (b : Bool) : (pairPolicy b).closed := by
  rw [Policy.closed_iff_last]
  intro s t t' y
  rfl

private def emptyWord : Word Bool 0 := fun i => Fin.elim0 i

local instance : Unique (Word Bool 0) :=
  ⟨⟨emptyWord⟩, fun _ => Subsingleton.elim _ _⟩

theorem oneKernel_mass (b : Bool) (y : Word Bool 1) :
    blockKernel channel onePolicy b y = if y 0 = b then 3/4 else 1/4 := by
  unfold blockKernel
  rw [policyOutputMass_closed channel (onePolicy b) (Policy.constant_closed b 1) false y,
    sum_words_succ (n := 0)]
  cases b <;> cases hy : y 0 <;>
    norm_num [Fintype.sum_bool, iidMass, pathMass, policyStepLaw, onePolicy, Policy.constant,
      Fin.prod_univ_succ, Fin.snoc, Fin.lastCases, channel_row_prob, hy]

theorem pairKernel_mass (b : Bool) (y : Word Bool 2) :
    blockKernel channel pairPolicy b y = if Bool.xor (y 0) (y 1) = b then 7/16 else 1/16 := by
  unfold blockKernel
  rw [policyOutputMass_closed channel (pairPolicy b) (pairPolicy_closed b) false y,
    sum_words_succ (n := 1)]
  simp_rw [sum_words_succ (n := 0)]
  cases b <;> cases hy₀ : y 0 <;> cases hy₁ : y 1 <;>
    norm_num [Fintype.sum_bool, iidMass, pathMass, policyStepLaw, pairPolicy, takeWord,
      Fin.prod_univ_succ, Fin.snoc, Fin.lastCases, channel_row_prob, hy₀, hy₁]

theorem oneKernel_pos (b : Bool) (y : Word Bool 1) : 0 < blockKernel channel onePolicy b y := by
  rw [oneKernel_mass]
  split <;> norm_num

theorem pairKernel_pos (b : Bool) (y : Word Bool 2) : 0 < blockKernel channel pairPolicy b y := by
  rw [pairKernel_mass]
  split <;> norm_num

private theorem entropy_form {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (1-p) * Real.log (2*(1-p)) + p * Real.log (2*p) = Real.log 2 - Real.binEntropy p := by
  rw [Real.binEntropy, Real.log_inv, Real.log_inv,
    Real.log_mul (by norm_num) (sub_pos.mpr hp₁).ne',
    Real.log_mul (by norm_num) hp.ne']
  ring

theorem oneKernel_information :
    DMC.information halfPrior (blockKernel channel onePolicy) = Real.log 2 - Real.binEntropy (1/4) := by
  have h (y : Word Bool 1) : DMC.outputMass halfPrior (blockKernel channel onePolicy) y = 1/2 := by
    cases hy : y 0 <;> norm_num [DMC.outputMass, halfPrior, Fintype.sum_bool, oneKernel_mass, hy]
  unfold DMC.information DMC.expected DMC.jointMass DMC.informationValue
  rw [Fintype.sum_prod_type]
  simp_rw [h, oneKernel_mass, sum_words_succ (n := 0)]
  norm_num [halfPrior, Fintype.sum_bool, Fin.snoc, Fin.lastCases]
  rw [← entropy_form (p := 1/4) (by norm_num) (by norm_num)]
  norm_num
  ring

theorem pairKernel_information :
    DMC.information halfPrior (blockKernel channel pairPolicy) = Real.log 2 - Real.binEntropy (1/8) := by
  have h (y : Word Bool 2) : DMC.outputMass halfPrior (blockKernel channel pairPolicy) y = 1/4 := by
    cases hy : Bool.xor (y 0) (y 1) <;>
      norm_num [DMC.outputMass, halfPrior, Fintype.sum_bool, pairKernel_mass, hy]
  unfold DMC.information DMC.expected DMC.jointMass DMC.informationValue
  rw [Fintype.sum_prod_type]
  simp_rw [h, pairKernel_mass, sum_words_succ (n := 1), sum_words_succ (n := 0)]
  norm_num [halfPrior, Fintype.sum_bool, Fin.snoc, Fin.lastCases]
  rw [← entropy_form (p := 1/8) (by norm_num) (by norm_num)]
  norm_num
  ring

theorem nonfeedback_lower : Real.log 2 - Real.binEntropy (1/4) ≤ capacity channel false := by
  apply capacity_lower_of_lt channel false false
  intro r hr hR
  apply achievable_of_closed_kernel_of_pos channel false false onePolicy
    (fun b => Policy.constant_closed b 1) oneKernel_pos false
    (fun _ b => Policy.constant_noFeedback b 1) Nat.one_pos
    halfPrior halfPrior_nonneg halfPrior_sum r hr
  simpa [oneKernel_information] using hR

theorem feedback_lower : (Real.log 2 - Real.binEntropy (1/8))/2 ≤ capacity channel true := by
  apply capacity_lower_of_lt channel false true
  intro r hr hR
  apply achievable_of_closed_kernel_of_pos channel false false pairPolicy
    pairPolicy_closed pairKernel_pos true (by simp) (by decide)
    halfPrior halfPrior_nonneg halfPrior_sum r hr
  rw [pairKernel_information]
  linarith

end FeedbackGain.ZS
