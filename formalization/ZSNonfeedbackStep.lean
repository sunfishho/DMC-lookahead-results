import ZSChannel
import Mathlib.Tactic

/-! The two conditional entropy estimates in the nonfeedback converse.
All entropies are in nats. -/

noncomputable section

namespace FeedbackGain.ZS

open Operational

/-- The entropy of the output of one fixed input when the state is fair. -/
def nonfeedbackEntropy : ℝ := Real.binEntropy (1 / 4)

/-- The proposed nonfeedback capacity, measured in nats. -/
def nonfeedbackRate : ℝ := Real.log 2 - nonfeedbackEntropy

theorem nonfeedbackRate_nonneg : 0 ≤ nonfeedbackRate :=
  sub_nonneg.mpr Real.binEntropy_le_log_two

def lookaheadCredit : ℝ := Real.log 2 / 6

theorem lookaheadCredit_nonneg : 0 ≤ lookaheadCredit := by
  unfold lookaheadCredit
  positivity

/-- A constant Boolean input rule uses no lookahead. -/
def usesNext (g : Bool → Bool) : ℝ := if g false = g true then 0 else 1

theorem usesNext_nonneg (g : Bool → Bool) : 0 ≤ usesNext g := by
  unfold usesNext
  split <;> norm_num

/-- Probability of sending true under a fair next state. -/
private def rowOnes (g : Bool → Bool) : ℝ :=
  ((if g false then 1 else 0) + (if g true then 1 else 0)) / 2

private def halfIndicator (u : ℝ) : ℝ := if u = 1/2 then 1 else 0

private theorem rowOnes_cases (g : Bool → Bool) :
    rowOnes g = 0 ∨ rowOnes g = 1/2 ∨ rowOnes g = 1 := by
  cases h₀ : g false <;> cases h₁ : g true <;> norm_num [rowOnes, h₀, h₁]

private theorem usesNext_eq (g : Bool → Bool) :
    usesNext g = halfIndicator (rowOnes g) := by
  cases h₀ : g false <;> cases h₁ : g true <;>
    norm_num [usesNext, halfIndicator, rowOnes, h₀, h₁]

private theorem entropy_chord {a b t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * Real.binEntropy a + t * Real.binEntropy b ≤
      Real.binEntropy ((1-t)*a + t*b) := by
  simpa [smul_eq_mul] using Real.strictConcave_binEntropy.concaveOn.2
    ha hb (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)

private theorem entropy_quarter_le {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 3/4) :
    nonfeedbackEntropy ≤ Real.binEntropy p := by
  have h := entropy_chord (a := 1/4) (b := 3/4) (t := 2*p-1/2)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [show (3/4 : ℝ) = 1 - 1/4 by norm_num, Real.binEntropy_one_sub] at h
  convert h using 1
  · unfold nonfeedbackEntropy
    ring
  · congr 1
    ring

private theorem entropy_quarter_le_five_sixths :
    nonfeedbackEntropy ≤ (5/6) * Real.log 2 := by
  have h := Real.strictMonoOn_log
    (show (2:ℝ)^14 ∈ Set.Ioi 0 from by norm_num)
    (show (3:ℝ)^9 ∈ Set.Ioi 0 from by norm_num)
    (show (2:ℝ)^14 < (3:ℝ)^9 from by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  unfold nonfeedbackEntropy
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    show (1-(1/4:ℝ)) = 3/4 by norm_num,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_one, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num at h ⊢
  linarith

private theorem half_entropy : Real.binEntropy (1/2) = Real.log 2 := by
  simp [one_div]

private theorem entropy_three_eighths :
    nonfeedbackEntropy + lookaheadCredit/2 ≤ Real.binEntropy (3/8) := by
  have h := entropy_chord (a := 1/4) (b := 1/2) (t := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [half_entropy] at h
  have hbound := entropy_quarter_le_five_sixths
  unfold lookaheadCredit nonfeedbackEntropy at hbound ⊢
  linarith

private theorem entropy_sixth :
    (2/3) * nonfeedbackEntropy ≤ Real.binEntropy (1/6) := by
  have h := entropy_chord (a := 0) (b := 1/4) (t := 2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [nonfeedbackEntropy] at h ⊢
  exact h

private theorem entropy_third :
    (2/3) * nonfeedbackEntropy + (1/3) * Real.log 2 ≤ Real.binEntropy (1/3) := by
  have h := entropy_chord (a := 1/4) (b := 1/2) (t := 1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [nonfeedbackEntropy, half_entropy] at h ⊢
  linarith

private theorem entropy_third' :
    (2/3) * Real.log 2 ≤ Real.binEntropy (1/3) := by
  have h := entropy_chord (a := 0) (b := 1/2) (t := 2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [half_entropy] at h
  exact h

private theorem freshEntropy (u v : ℝ)
    (hu : u = 0 ∨ u = 1/2 ∨ u = 1) (hv : v = 0 ∨ v = 1/2 ∨ v = 1) :
    nonfeedbackEntropy + lookaheadCredit * ((halfIndicator u + halfIndicator v)/2) ≤
      Real.binEntropy ((1+u+v)/4) := by
  have hfive := entropy_quarter_le_five_sixths
  have hthree := entropy_three_eighths
  have hfiveEighths : Real.binEntropy (5/8) = Real.binEntropy (3/8) := by
    rw [show (5/8:ℝ) = 1 - 3/8 by norm_num, Real.binEntropy_one_sub]
  have hthreeQuarters : Real.binEntropy (3/4) = nonfeedbackEntropy := by
    rw [show (3/4:ℝ) = 1 - 1/4 by norm_num, Real.binEntropy_one_sub, nonfeedbackEntropy]
  unfold nonfeedbackEntropy at hfive hthree
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    norm_num [halfIndicator, half_entropy, hfiveEighths, hthreeQuarters,
      nonfeedbackEntropy, lookaheadCredit] at * <;>
    unfold lookaheadCredit at * <;>
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

private theorem informativeEntropy (u v : ℝ)
    (hu : u = 0 ∨ u = 1/2 ∨ u = 1) (hv : v = 0 ∨ v = 1/2 ∨ v = 1) :
    nonfeedbackEntropy + lookaheadCredit * ((halfIndicator u + halfIndicator v)/2 - 1)
      ≤ 1/4 * Real.binEntropy ((1+v)/2) + 3/4 * Real.binEntropy ((1+2*u+v)/6) := by
  have hfive := entropy_quarter_le_five_sixths
  have hsix := entropy_sixth
  have hthree := entropy_third
  have hthree' := entropy_third'
  have htwoThirds : Real.binEntropy (2/3) = Real.binEntropy (1/3) := by
    rw [show (2/3:ℝ) = 1 - 1/3 by norm_num, Real.binEntropy_one_sub]
  have hfiveTwelfths := entropy_quarter_le
    (p := 5/12) (by norm_num) (by norm_num)
  have hsevenTwelfths := entropy_quarter_le
    (p := 7/12) (by norm_num) (by norm_num)
  have hthreeQuarters : Real.binEntropy (3/4) = nonfeedbackEntropy := by
    rw [show (3/4:ℝ) = 1 - 1/4 by norm_num, Real.binEntropy_one_sub, nonfeedbackEntropy]
  unfold nonfeedbackEntropy at hfive hsix hthree hfiveTwelfths hsevenTwelfths
  rcases hv with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;>
    norm_num [halfIndicator, half_entropy, htwoThirds, hthreeQuarters, lookaheadCredit,
      nonfeedbackEntropy] at * <;>
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

private theorem informativeEntropy_flip (u v : ℝ)
    (hu : u = 0 ∨ u = 1/2 ∨ u = 1) (hv : v = 0 ∨ v = 1/2 ∨ v = 1) :
    nonfeedbackEntropy + lookaheadCredit * ((halfIndicator u + halfIndicator v)/2 - 1)
      ≤ 1/4 * Real.binEntropy (u/2) + 3/4 * Real.binEntropy ((2+u+2*v)/6) := by
  have hf u (hu : u = 0 ∨ u = 1/2 ∨ u = 1) :
      (1-u = 0 ∨ 1-u = 1/2 ∨ 1-u = 1) ∧ halfIndicator (1-u) = halfIndicator u := by
    rcases hu with rfl|rfl|rfl <;> norm_num [halfIndicator]
  have h := informativeEntropy (1-v) (1-u) (hf v hv).1 (hf u hu).1
  rw [(hf v hv).2, (hf u hu).2,
    show (1+(1-u))/2 = 1-u/2 by ring,
    show (1+2*(1-v)+(1-u))/6 = 1-(2+u+2*v)/6 by ring,
    Real.binEntropy_one_sub, Real.binEntropy_one_sub, add_comm (halfIndicator v)] at h
  exact h

/-- Probability of the previous output after averaging over the fair current state. -/
def previousMass (s : Bool) (g : Bool → Bool) (z : Bool) : ℝ :=
  ∑ b : Bool, channel.prior.prob b * (channel.row (g b) s).prob z

/-- Joint mass of the previous and current outputs with the older state history fixed. -/
def pairMass (s : Bool) (g : Bool → Bool) (f : Bool → Bool → Bool) (z y : Bool) : ℝ :=
  ∑ b : Bool, channel.prior.prob b * (channel.row (g b) s).prob z *
    ∑ t : Bool, channel.prior.prob t * (channel.row (f b t) b).prob y

private theorem pairMass_sum (s : Bool) (g : Bool → Bool) (f : Bool → Bool → Bool) (z : Bool) :
    ∑ y : Bool, pairMass s g f z y = previousMass s g z := by
  unfold pairMass previousMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, Distribution.sum_one, mul_one]

private theorem current_row_true (f : Bool → Bool → Bool) (b : Bool) :
    (∑ t : Bool, channel.prior.prob t * (channel.row (f b t) b).prob true) =
      ((if b then 1 else 0) + rowOnes (f b)) / 2 := by
  cases b <;> simp [channel_row_prob, rowOnes] <;> ring

/-- The average divergence of the next output conditioned on the previous output. -/
def pairCost (s : Bool) (g : Bool → Bool) (f : Bool → Bool → Bool) : ℝ :=
  ∑ z : Bool, previousMass s g z *
    finiteKL (fun y => pairMass s g f z y / previousMass s g z) fairBit.prob

private theorem pairCost_entropy (s : Bool) (g : Bool → Bool)
    (f : Bool → Bool → Bool) :
    pairCost s g f = ∑ z : Bool, previousMass s g z *
      (Real.log 2 - Real.binEntropy (pairMass s g f z true / previousMass s g z)) := by
  unfold pairCost
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : previousMass s g z = 0
  · simp [h]
  rw [bitKL_eq]
  simp only [← Finset.sum_div, pairMass_sum, div_self h]

/-- The previous input contributes one unit of lookahead credit if it depends on
the current state. The current rule pays the mean credit of its two rows. -/
theorem pairCost_le (s : Bool) (g : Bool → Bool) (f : Bool → Bool → Bool) :
    pairCost s g f ≤ nonfeedbackRate +
      lookaheadCredit * (usesNext g - (usesNext (f false) + usesNext (f true))/2) := by
  have hf := freshEntropy (rowOnes (f false)) (rowOnes (f true))
    (rowOnes_cases _) (rowOnes_cases _)
  have hi := informativeEntropy (rowOnes (f false)) (rowOnes (f true))
    (rowOnes_cases _) (rowOnes_cases _)
  have hj := informativeEntropy_flip (rowOnes (f false)) (rowOnes (f true))
    (rowOnes_cases _) (rowOnes_cases _)
  rw [pairCost_entropy, usesNext_eq (f false), usesNext_eq (f true)]
  simp only [pairMass, current_row_true, previousMass]
  cases s <;> cases h₀ : g false <;> cases h₁ : g true <;>
    norm_num [Fintype.sum_bool, channel_row_prob, usesNext, h₀, h₁, nonfeedbackRate] <;>
    ring_nf at hf hi hj ⊢ <;> linarith

/-- The first step has a fair current state and no previous observation. -/
theorem freshCost_le (f : Bool → Bool → Bool) :
    finiteKL (fun y => ∑ b : Bool, channel.prior.prob b *
      ∑ t : Bool, channel.prior.prob t * (channel.row (f b t) b).prob y) fairBit.prob ≤
      nonfeedbackRate - lookaheadCredit * ((usesNext (f false) + usesNext (f true))/2) := by
  have hsum (b : Bool) : (∑ y : Bool, ∑ t : Bool, channel.prior.prob t *
      (channel.row (f b t) b).prob y) = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Distribution.sum_one, mul_one]
  have hsum' : (∑ y : Bool, ∑ b : Bool, channel.prior.prob b *
      ∑ t : Bool, channel.prior.prob t * (channel.row (f b t) b).prob y) = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hsum, mul_one, Distribution.sum_one]
  rw [bitKL_eq _ hsum']
  simp only [current_row_true]
  simp only [Fintype.sum_bool, channel_prior_prob, Bool.false_eq_true, ite_false, ite_true]
  rw [show (1/2:ℝ) * ((1 + rowOnes (f true))/2) +
    1/2 * ((0 + rowOnes (f false))/2) = (1+rowOnes (f false)+rowOnes (f true))/4 by ring,
    usesNext_eq (f false), usesNext_eq (f true)]
  have hf := freshEntropy (rowOnes (f false)) (rowOnes (f true))
    (rowOnes_cases _) (rowOnes_cases _)
  unfold nonfeedbackRate
  linarith

end FeedbackGain.ZS
