import Operational
import OperationalKL
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The i.i.d. ZS channel: on each use, a fair selector passes either the
input or the current state. The finite coding model uses natural logarithms. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational

/-- The distribution of each independent state bit. -/
def fairBit : Distribution Bool where
  prob := fun _ => 1 / 2
  nonneg := by intro; norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- The selector passes the input or state with probability one half each. -/
def row (x s : Bool) : Distribution Bool where
  prob := fun y => ((if y = x then 1 else 0) + (if y = s then 1 else 0)) / 2
  nonneg := by intro y; cases x <;> cases s <;> cases y <;> norm_num
  sum_one := by cases x <;> cases s <;> norm_num [Fintype.sum_bool]

def channel : StateChannel Bool Bool Bool := ⟨fairBit, row⟩

@[simp] theorem channel_prior_prob (s : Bool) : channel.prior.prob s = 1 / 2 := rfl

theorem channel_row_prob (x s y : Bool) :
    (channel.row x s).prob y = ((if y = x then 1 else 0) + (if y = s then 1 else 0)) / 2 := rfl

@[simp] theorem fairBit_prob (s : Bool) : fairBit.prob s = 1 / 2 := rfl

theorem fairBit_pos (s : Bool) : 0 < fairBit.prob s := by norm_num

/-- For a bit distribution, divergence from the fair bit is the gap
between its entropy and the entropy of the fair bit. -/
theorem bitKL_eq (p : Bool → ℝ) (hp : ∑ y, p y = 1) :
    finiteKL p fairBit.prob = Real.log 2 - Real.binEntropy (p true) := by
  have hp' : p false = 1 - p true := by
    simp only [Fintype.sum_bool] at hp
    linarith
  unfold finiteKL
  simp only [Fintype.sum_bool, fairBit_prob]
  rw [mul_log_div_eq_sub (by norm_num : (0 : ℝ) < 1 / 2),
    mul_log_div_eq_sub (by norm_num : (0 : ℝ) < 1 / 2),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hp', Real.negMulLog,
    Real.negMulLog, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub]
  rw [hp']
  ring

end FeedbackGain.ZS
