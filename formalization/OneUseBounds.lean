import Posterior
import BoundsAnalysis
import BoundsKL

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

/-! Quantitative one-use bounds for tables whose entries are state labels.

The output distribution is compared in KL divergence with a reference
distribution at a shifted mean. The next-state mean is compared with its
leading cross-moment term. The two errors are uniform over the input table
and current belief. Completing the square gives an explicit loss for each
table that fails to send the next state. -/

namespace FeedbackGain

open scoped BigOperators Matrix
open Set

section Expectation

variable {ι : Type*} [Fintype ι]

noncomputable def weightedMean (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

theorem weightedMean_congr (w : ι → ℝ) {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    weightedMean w f = weightedMean w g := by rw [funext h]

theorem weightedMean_add (w f g : ι → ℝ) :
    weightedMean w (fun i => f i + g i) = weightedMean w f + weightedMean w g := by
  simp [weightedMean, mul_add, Finset.sum_add_distrib]

theorem weightedMean_sub (w f g : ι → ℝ) :
    weightedMean w (fun i => f i - g i) = weightedMean w f - weightedMean w g := by
  simp [weightedMean, mul_sub, Finset.sum_sub_distrib]

theorem weightedMean_const_mul (w f : ι → ℝ) (c : ℝ) :
    weightedMean w (fun i => c * f i) = c * weightedMean w f := by
  simp only [weightedMean, Finset.mul_sum, mul_left_comm]

theorem weightedMean_mul_const (w f : ι → ℝ) (c : ℝ) :
    weightedMean w (fun i => f i * c) = weightedMean w f * c := by
  simp only [weightedMean, Finset.sum_mul, mul_assoc]

theorem weightedMean_const (w : ι → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    weightedMean w (fun _ => c) = c := by
  simp [weightedMean, ← Finset.sum_mul, hw]

theorem weightedMean_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) : weightedMean w f ≤ weightedMean w g := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem abs_weightedMean_le (w : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i) {f : ι → ℝ} :
    |weightedMean w f| ≤ weightedMean w (fun i => |f i|) := by
  unfold weightedMean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, abs_of_nonneg (hw₀ _)]
  exact le_rfl

theorem abs_weightedMean_le_const (w : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) {f : ι → ℝ} {c : ℝ} (hf : ∀ i, |f i| ≤ c) :
    |weightedMean w f| ≤ c := by
  calc
    _ ≤ weightedMean w (fun i => |f i|) := abs_weightedMean_le w hw₀
    _ ≤ weightedMean w (fun _ => c) := weightedMean_le w hw₀ hf
    _ = c := weightedMean_const w hw₁ c

theorem weightedMean_ge_term (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) (j : ι) :
    w j * f j ≤ weightedMean w f := by
  exact Finset.single_le_sum (f := fun i => w i * f i) (fun i _ => mul_nonneg (hw i) (hf i))
    (Finset.mem_univ _)

end Expectation

noncomputable def label (s : State) : ℝ := stateLabel s

def Table := State → State → State

noncomputable def tableWeight (p : State → ℝ) : State × State → ℝ :=
  fun (s, _) => p s / 21

noncomputable def tableMean (p : State → ℝ) (f : State × State → ℝ) : ℝ :=
  weightedMean (tableWeight p) f

theorem tableWeight_nonneg {p : State → ℝ} (hp : ∀ s, 0 ≤ p s) (st : State × State) :
    0 ≤ tableWeight p st := by exact div_nonneg (hp st.1) (by norm_num)

theorem tableWeight_sum {p : State → ℝ} (hp : ∑ s, p s = 1) :
    ∑ st, tableWeight p st = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [tableWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = ∑ s, p s := Finset.sum_congr rfl fun _ _ => by norm_num; ring
    _ = 1 := hp

theorem tableMean_left (p f : State → ℝ) :
    tableMean p (fun st => f st.1) = weightedMean p f := by
  unfold tableMean weightedMean
  rw [Fintype.sum_prod_type]
  simp only [tableWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by norm_num; ring

theorem tableMean_prod (p f g : State → ℝ) :
    tableMean p (fun st => f st.1 * g st.2) =
      weightedMean p f * (∑ t, g t) / 21 := by
  unfold tableMean weightedMean
  rw [Fintype.sum_prod_type]
  calc
    (∑ s : State, ∑ t : State, tableWeight p (s,t) * (f s*g t)) =
        ∑ s : State, ∑ t : State, (p s*f s/21)*g t := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      unfold tableWeight
      ring
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]; ring

theorem label_abs_le (s : State) : |label s| ≤ 13 := by
  have h : |stateLabel s| ≤ 13 := by fin_cases s <;> norm_num [stateLabel]
  unfold label
  exact_mod_cast h

theorem label_moments :
    (∑ s : State, label s) = 0 ∧
    (∑ s : State, label s ^ 2) = 21 * 58 ∧
    (∑ s : State, label s ^ 3) = 0 := by
  unfold label
  exact ⟨by exact_mod_cast state_moments.1, by exact_mod_cast state_moments.2.1,
    by exact_mod_cast state_moments.2.2⟩

theorem tableMean_second_moment {p : State → ℝ} (hp : ∑ s, p s = 1) :
    tableMean p (fun st => label st.2 ^ 2) = 58 := by
  have h := tableMean_prod p (fun _ => 1) (fun s => label s ^ 2)
  simpa [weightedMean, hp, label_moments.2.1] using h

theorem tableMean_next_cancel (p f : State → ℝ) :
    tableMean p (fun st => f st.1 * label st.2) = 0 := by
  rw [tableMean_prod, label_moments.1]
  ring

private def intLabel : State → ℤ :=
  ![-12,-11,-10,-9,-8,-7,-6,-4,-3,0,1,2,3,4,5,6,7,8,9,12,13]

private theorem label_eq_int (s : State) : label s = intLabel s := by
  fin_cases s <;> norm_num [label, stateLabel, intLabel]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 400000 in
private theorem intLabel_mismatch :
    ∀ s t : State, s ≠ t → (1 : ℤ) ≤ (intLabel s - intLabel t)^2 := by decide

theorem label_mismatch {s t : State} (hst : s ≠ t) :
    1 ≤ (label s - label t)^2 := by
  rw [label_eq_int, label_eq_int]
  exact_mod_cast intLabel_mismatch s t hst

theorem label_plus_one (s : State) : 1 ≤ (label s + label 10)^2 := by
  have h : ∀ i : State, (1 : ℤ) ≤ (intLabel i + intLabel 10)^2 := by decide
  rw [label_eq_int, label_eq_int]
  exact_mod_cast h s

theorem tableMean_mismatch {p : State → ℝ} (hp : ∀ s, 1/126 ≤ p s)
    (J : Table) (hne : ∃ s t, J s t ≠ t) :
    1/(6*21^2 : ℝ) ≤ min
      (tableMean p (fun st => (label (J st.1 st.2) - label st.2)^2))
      (tableMean p (fun st => (label (J st.1 st.2) + label st.2)^2)) := by
  have hp₀ : ∀ s, 0 ≤ p s := fun s => (by norm_num : (0 : ℝ) ≤ 1/126).trans (hp s)
  obtain ⟨s, t, hst⟩ := hne
  apply le_min
  · have he := weightedMean_ge_term (tableWeight p)
      (fun st => (label (J st.1 st.2) - label st.2)^2) (tableWeight_nonneg hp₀)
      (fun _ => sq_nonneg _) (s,t)
    apply le_trans _ he
    have h₁ := label_mismatch hst
    have h₂ : 1/(6*21^2 : ℝ) ≤ tableWeight p (s,t) := by
      unfold tableWeight
      linarith [hp s]
    simpa using (mul_le_mul h₂ h₁ (by norm_num) (tableWeight_nonneg hp₀ (s,t)))
  · have he := weightedMean_ge_term (tableWeight p)
      (fun st => (label (J st.1 st.2) + label st.2)^2) (tableWeight_nonneg hp₀)
      (fun _ => sq_nonneg _) (s,10)
    apply le_trans _ he
    have h₂ : 1/(6*21^2 : ℝ) ≤ tableWeight p (s,10) := by
      unfold tableWeight
      linarith [hp s]
    simpa using (mul_le_mul h₂ (label_plus_one (J s 10)) (by norm_num)
      (tableWeight_nonneg hp₀ (s,10)))

theorem tableMean_completeSquare {p : State → ℝ} (hp : ∑ s, p s = 1) (J : Table) :
    min (tableMean p (fun st => (label (J st.1 st.2) - label st.2)^2))
        (tableMean p (fun st => (label (J st.1 st.2) + label st.2)^2)) =
      tableMean p (fun st => label (J st.1 st.2)^2) + 58 -
        2 * |tableMean p (fun st => label st.2 * label (J st.1 st.2))| := by
  have h₁ : tableMean p (fun st => (label (J st.1 st.2) - label st.2)^2) =
      tableMean p (fun st => label (J st.1 st.2)^2) + 58 -
        2 * tableMean p (fun st => label st.2 * label (J st.1 st.2)) := by
    calc
      _ = tableMean p (fun st => label (J st.1 st.2)^2 + label st.2^2 -
        2 * (label st.2 * label (J st.1 st.2))) :=
        weightedMean_congr _ (fun _ => by ring)
      _ = _ := by
        unfold tableMean
        rw [weightedMean_sub, weightedMean_add, weightedMean_const_mul]
        rw [show weightedMean (tableWeight p) (fun st => label st.2 ^ 2) = 58 from
          tableMean_second_moment hp]
  have h₂ : tableMean p (fun st => (label (J st.1 st.2) + label st.2)^2) =
      tableMean p (fun st => label (J st.1 st.2)^2) + 58 +
        2 * tableMean p (fun st => label st.2 * label (J st.1 st.2)) := by
    calc
      _ = tableMean p (fun st => label (J st.1 st.2)^2 + label st.2^2 +
        2 * (label st.2 * label (J st.1 st.2))) :=
        weightedMean_congr _ (fun _ => by ring)
      _ = _ := by
        unfold tableMean
        rw [weightedMean_add, weightedMean_add, weightedMean_const_mul]
        rw [show weightedMean (tableWeight p) (fun st => label st.2 ^ 2) = 58 from
          tableMean_second_moment hp]
  rw [h₁, h₂]
  rcases le_total 0 (tableMean p (fun st => label st.2 * label (J st.1 st.2))) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]
    ring

noncomputable def referenceRatio (u : ℝ) : Output → ℝ :=
  ![1,1,3/2+epsilon*u,1/2-epsilon*u,1,1]

noncomputable def integerRatioReal (j s b₁ b₂ z : ℝ) : Output → ℝ :=
  let correction := epsilon^3 * (58-j^2)/8
  let remaining := 1 - epsilon^2*j - (b₁+3*b₂)/4 + epsilon^4*j*(20/21+z)
  ![1 + epsilon^2*j + b₁, 1 + epsilon^2*j + b₂,
    3/2 + epsilon*s + correction + epsilon^4*j*(1/21-z),
    1/2 - epsilon*s - correction - epsilon^4*j, remaining, remaining]

theorem cast_integerRatios (j s b₁ b₂ z : ℚ) (y : Output) :
    (integerRatios j s b₁ b₂ z y : ℝ) = integerRatioReal j s b₁ b₂ z y := by
  fin_cases y <;> simp [integerRatios, integerRatioReal, eps, epsilon]

noncomputable def referenceShift (s j : ℝ) : ℝ := s - epsilon^2 * (j^2 - 58) / 8

noncomputable def rawError (y : Output) : ℝ :=
  if y.val = 2 ∨ y.val = 3 then 13*epsilon^4 else 14*epsilon^2

theorem ratio_discrepancy (j s b₁ b₂ z : ℝ)
    (hj : |j| ≤ 13) (hb₁ : |b₁| ≤ epsilon^4) (hb₂ : |b₂| ≤ epsilon^4)
    (hz : z = 0 ∨ z = 1) (y : Output) :
    |integerRatioReal j s b₁ b₂ z y - referenceRatio (referenceShift s j) y| ≤
      rawError y := by
  rw [abs_le] at hj hb₁ hb₂ ⊢
  rcases hz with rfl | rfl <;> fin_cases y <;>
    norm_num [integerRatioReal, referenceRatio, referenceShift, rawError, epsilon] at * <;>
    constructor <;> linarith [hj.1, hj.2, hb₁.1, hb₁.2, hb₂.1, hb₂.2]

def outputSign : Output → ℝ := ![1,1,0,0,-1,-1]

theorem ratio_delta_error (j s b₁ b₂ z : ℝ)
    (hj : |j| ≤ 13) (hb₁ : |b₁| ≤ epsilon^4) (hb₂ : |b₂| ≤ epsilon^4)
    (hz : z = 0 ∨ z = 1) (y : Output) :
    |integerRatioReal j s b₁ b₂ z y - referenceRatio s y -
        epsilon^2 * outputSign y * j| ≤ 16 * epsilon^3 := by
  rw [abs_le] at hj hb₁ hb₂ ⊢
  have hJlo : 0 ≤ 13+j := by linarith [hj.1]
  have hJhi : 0 ≤ 13-j := by linarith [hj.2]
  have hJ₂ : j^2 ≤ 169 := by nlinarith [mul_nonneg hJhi hJlo]
  rcases hz with rfl | rfl <;> fin_cases y <;>
    norm_num [integerRatioReal, referenceRatio, outputSign, epsilon] at * <;>
    constructor <;>
    linarith [hj.1, hj.2, hb₁.1, hb₁.2, hb₂.1, hb₂.2, sq_nonneg j, hJ₂]

noncomputable def realQ (y : Output) : ℝ := Q y

noncomputable def cellRatio (B : Fin 2 → Matrix State State ℚ) (J : Table)
    (y : Output) (st : State × State) : ℝ :=
  let j := J st.1 st.2
  integerRatioReal (label j) (label st.1) (B 0 j st.1) (B 1 j st.1)
    (if stateLabel st.1 = 0 then 1 else 0) y

theorem cellRatio_transition (B : Fin 2 → Matrix State State ℚ) (J : Table)
    (y : Output) (st : State × State) :
    realQ y * cellRatio B J y st = (transition B (.inr (J st.1 st.2)) st.1 y : ℝ) := by
  unfold transition cellRatio realQ label
  push_cast
  split <;> simp [cast_integerRatios]

theorem realQ_pos (y : Output) : 0 < realQ y := by fin_cases y <;> norm_num [realQ, Q]

theorem realQ_sum : ∑ y, realQ y = 1 := by norm_num [realQ, Q, Fin.sum_univ_succ]

theorem cellRatio_discrepancy (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4)
    (J : Table) (y : Output) (st : State × State) :
    |cellRatio B J y st -
        referenceRatio (referenceShift (label st.1) (label (J st.1 st.2))) y| ≤ rawError y := by
  unfold cellRatio
  apply ratio_discrepancy _ _ _ _ _ (label_abs_le _)
  · simpa [epsilon, eps] using (show |(B 0 (J st.1 st.2) st.1 : ℝ)| ≤ ((eps^4 : ℚ) : ℝ) by exact_mod_cast hB ..)
  · simpa [epsilon, eps] using (show |(B 1 (J st.1 st.2) st.1 : ℝ)| ≤ ((eps^4 : ℚ) : ℝ) by exact_mod_cast hB ..)
  · split <;> simp

theorem cellRatio_delta_error (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4)
    (J : Table) (y : Output) (st : State × State) :
    |cellRatio B J y st - referenceRatio (label st.1) y -
        epsilon^2 * outputSign y * label (J st.1 st.2)| ≤ 16 * epsilon^3 := by
  unfold cellRatio
  apply ratio_delta_error _ _ _ _ _ (label_abs_le _)
  · simpa [epsilon, eps] using (show |(B 0 (J st.1 st.2) st.1 : ℝ)| ≤ ((eps^4 : ℚ) : ℝ) by exact_mod_cast hB ..)
  · simpa [epsilon, eps] using (show |(B 1 (J st.1 st.2) st.1 : ℝ)| ≤ ((eps^4 : ℚ) : ℝ) by exact_mod_cast hB ..)
  · split <;> simp

noncomputable def integerOut (B : Fin 2 → Matrix State State ℚ) (p : State → ℝ)
    (J : Table) (y : Output) : ℝ :=
  realQ y * tableMean p (cellRatio B J y)

noncomputable def referenceOut (u : ℝ) (y : Output) : ℝ :=
  realQ y * referenceRatio u y

theorem referenceRatio_bounds {u : ℝ} (hu : u ∈ meanInterval) (y : Output) :
    1/3 ≤ referenceRatio u y ∧ referenceRatio u y ≤ 2 := by
  have hl := hu.1
  have hr := hu.2
  fin_cases y <;> norm_num [referenceRatio, epsilon] <;> constructor <;> linarith

theorem cellRatio_bounds (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (J : Table) (y : Output) (st : State × State) :
    1/3 ≤ cellRatio B J y st ∧ cellRatio B J y st ≤ 2 := by
  let j := J st.1 st.2
  have hl (s : State) : |stateLabel s| ≤ 13 := by fin_cases s <;> norm_num [stateLabel]
  have hz : (if stateLabel st.1 = 0 then (1 : ℚ) else 0) = 0 ∨
      (if stateLabel st.1 = 0 then (1 : ℚ) else 0) = 1 := by split <;> simp
  have h := integer_ratio_bounds (stateLabel j) (stateLabel st.1) (B 0 j st.1)
    (B 1 j st.1) _ (hl _) (hl _) (hB ..) (hB ..) hz y
  rw [← show (integerRatios (stateLabel j) (stateLabel st.1) (B 0 j st.1) (B 1 j st.1)
      (if stateLabel st.1 = 0 then 1 else 0) y : ℝ) = cellRatio B J y st by
        rw [cast_integerRatios]; simp [cellRatio, j, label]; split <;> simp]
  exact ⟨by simpa using (Rat.cast_le.mpr h.1 : ((1/3 : ℚ) : ℝ) ≤ _),
    by simpa using (Rat.cast_le.mpr h.2 : _ ≤ ((2 : ℚ) : ℝ))⟩

theorem integerOut_lower (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) (y : Output) :
    realQ y / 3 ≤ integerOut B p J y := by
  have h := weightedMean_le (tableWeight p) (tableWeight_nonneg hp)
    (fun st => (cellRatio_bounds B hB J y st).1)
  rw [weightedMean_const _ (tableWeight_sum hp₁)] at h
  calc
    realQ y / 3 = realQ y * (1/3) := by ring
    _ ≤ integerOut B p J y := mul_le_mul_of_nonneg_left h (realQ_pos y).le

theorem integerOut_positive (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) (y : Output) :
    0 < integerOut B p J y :=
  (div_pos (realQ_pos y) (by norm_num)).trans_le (integerOut_lower B hB p hp hp₁ J y)

theorem referenceOut_sum (u : ℝ) : ∑ y, referenceOut u y = 1 := by
  norm_num [referenceOut, referenceRatio, realQ, Q, Fin.sum_univ_succ]
  ring

theorem integerOut_sum (B : Fin 2 → Matrix State State ℚ)
    (p : State → ℝ) (hp₁ : ∑ s, p s = 1) (J : Table) :
    ∑ y, integerOut B p J y = 1 := by
  have he (y : Output) (st : State × State) :
      realQ y * (tableWeight p st * cellRatio B J y st) =
        tableWeight p st * (transition B (.inr (J st.1 st.2)) st.1 y : ℝ) := by
    rw [← cellRatio_transition B J]
    ring
  unfold integerOut tableMean weightedMean
  simp only [Finset.mul_sum, he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Rat.cast_sum, sum_transition, Rat.cast_one, mul_one]
  exact tableWeight_sum hp₁

theorem weightedMean_referenceRatio {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (hw : ∑ i, w i = 1) (y : Output) :
    weightedMean w (fun i => referenceRatio (u i) y) =
      referenceRatio (weightedMean w u) y := by
  fin_cases y <;> simp [referenceRatio, weightedMean_const _ hw,
    weightedMean_add, weightedMean_sub, weightedMean_const_mul]

noncomputable def currentMean (p : State → ℝ) : ℝ := weightedMean p label
noncomputable def jSecondMoment (p : State → ℝ) (J : Table) : ℝ :=
  tableMean p (fun st => label (J st.1 st.2)^2)
noncomputable def jNextCrossMoment (p : State → ℝ) (J : Table) : ℝ :=
  tableMean p (fun st => label st.2 * label (J st.1 st.2))
noncomputable def meanShift (p : State → ℝ) (J : Table) : ℝ :=
  -(epsilon^2 / 8) * (jSecondMoment p J - 58)

theorem meanReferenceShift (p : State → ℝ) (hp₁ : ∑ s, p s = 1) (J : Table) :
    tableMean p (fun st => referenceShift (label st.1) (label (J st.1 st.2))) =
      currentMean p + meanShift p J := by
  have h (st : State × State) : referenceShift (label st.1) (label (J st.1 st.2)) =
      label st.1 - epsilon^2/8 * (label (J st.1 st.2)^2 - 58) := by
    unfold referenceShift
    ring
  rw [show (fun st => referenceShift (label st.1) (label (J st.1 st.2))) =
    (fun st : State × State => label st.1 - epsilon^2/8 * (label (J st.1 st.2)^2 - 58))
      from funext h]
  unfold tableMean
  rw [weightedMean_sub, weightedMean_const_mul, weightedMean_sub,
    weightedMean_const _ (tableWeight_sum hp₁), ← tableMean, tableMean_left]
  unfold currentMean meanShift jSecondMoment tableMean
  ring

theorem integerOut_close (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4)
    (p : State → ℝ) (hp : ∀ s, 0 ≤ p s) (hp₁ : ∑ s, p s = 1) (J : Table) (y : Output) :
    |integerOut B p J y - referenceOut (currentMean p + meanShift p J) y| ≤
      rawError y * realQ y := by
  have he : tableMean p (fun st => referenceRatio
          (referenceShift (label st.1) (label (J st.1 st.2))) y) =
      referenceRatio (currentMean p + meanShift p J) y := by
    have hw := weightedMean_referenceRatio (tableWeight p)
      (fun st => referenceShift (label st.1) (label (J st.1 st.2)))
      (tableWeight_sum hp₁) y
    unfold tableMean at *
    rw [hw]
    change referenceRatio (tableMean p _) y = _
    rw [meanReferenceShift p hp₁ J]
  have hg := abs_weightedMean_le_const (tableWeight p)
    (tableWeight_nonneg hp) (tableWeight_sum hp₁) (cellRatio_discrepancy B hB J y)
  rw [weightedMean_sub, ← tableMean, ← tableMean, he] at hg
  unfold integerOut referenceOut
  rw [← mul_sub, abs_mul, abs_of_pos (realQ_pos y), mul_comm (rawError y)]
  exact mul_le_mul_of_nonneg_left hg (realQ_pos y).le

theorem currentMean_abs_le (p : State → ℝ) (hp : ∀ s, 0 ≤ p s) (hp₁ : ∑ s, p s = 1) :
    |currentMean p| ≤ 13 :=
  abs_weightedMean_le_const p hp hp₁ label_abs_le

theorem meanShift_abs_le (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    |meanShift p J| ≤ 14 * epsilon^2 := by
  have h₁ (s : State) : |label s ^ 2 - 58| ≤ 112 := by
    have h := pow_le_pow_left₀ (abs_nonneg (label s)) (label_abs_le s) 2
    rw [sq_abs] at h
    apply abs_le.2
    constructor <;> linarith [sq_nonneg (label s)]
  have h₂ := abs_weightedMean_le_const (tableWeight p)
    (tableWeight_nonneg hp) (tableWeight_sum hp₁)
    (f := fun st => label (J st.1 st.2)^2 - 58)
    (fun st => h₁ (J st.1 st.2))
  rw [weightedMean_sub, weightedMean_const _ (tableWeight_sum hp₁)] at h₂
  change |jSecondMoment p J - 58| ≤ 112 at h₂
  unfold meanShift
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ (epsilon^2 / 8) * 112 := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem currentMean_mem (p : State → ℝ) (hp : ∀ s, 0 ≤ p s) (hp₁ : ∑ s, p s = 1) :
    currentMean p ∈ meanInterval := by
  have h := abs_le.mp (currentMean_abs_le p hp hp₁)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem shiftedMean_mem (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    currentMean p + meanShift p J ∈ meanInterval := by
  have h := (abs_add_le (currentMean p) (meanShift p J)).trans
    (add_le_add (currentMean_abs_le p hp hp₁) (meanShift_abs_le p hp hp₁ J))
  have h' : 13 + 14 * epsilon^2 ≤ (14 : ℝ) := by norm_num [epsilon]
  exact abs_le.mp (h.trans h')

theorem referenceOut_relEntropy {u : ℝ} (hu : u ∈ meanInterval) :
    relEntropy (referenceOut u) realQ = potentialF u := by
  have h₀ := bias_bounds hu
  have hp : 0 < bias u := by linarith [h₀.1]
  have hq : 0 < 1 - bias u := by linarith [h₀.2]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold relEntropy referenceOut
  simp only [mul_div_cancel_left₀ _ (realQ_pos _).ne']
  norm_num [Fin.sum_univ_succ, referenceRatio, realQ, Q, Real.log_one]
  rw [show (3/2 : ℝ) + epsilon*u = 2*bias u by unfold bias; ring,
    show (1/2 : ℝ) - epsilon*u = 2*(1-bias u) by unfold bias; ring]
  rw [Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hq.ne']
  unfold potentialF Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  field_simp [hlog]
  ring

theorem integer_raw_linearError (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    |relEntropy (integerOut B p J) realQ - potentialF (currentMean p) -
      potentialFPrime 0 * meanShift p J| ≤ 2048 * epsilon^4 := by
  let u := currentMean p
  let d := meanShift p J
  have hu := currentMean_mem p hp hp₁
  have hr := shiftedMean_mem p hp hp₁ J
  have hQratio (y : Output) : referenceOut (u+d) y / realQ y = referenceRatio (u+d) y := by
    unfold referenceOut
    exact mul_div_cancel_left₀ _ (realQ_pos y).ne'
  have hnear₁ (y : Output) :
      |integerOut B p J y - referenceOut (u+d) y| ≤ (14*epsilon^2)*realQ y := by
    apply (integerOut_close B hB p hp hp₁ J y).trans
    apply mul_le_mul_of_nonneg_right _ (realQ_pos y).le
    unfold rawError
    split <;> norm_num [epsilon]
  have hnear₂ (y : Output) (hneq : referenceOut (u+d) y ≠ realQ y) :
      |integerOut B p J y - referenceOut (u+d) y| ≤ (13*epsilon^4)*realQ y := by
    apply (integerOut_close B hB p hp hp₁ J y).trans
    apply mul_le_mul_of_nonneg_right _ (realQ_pos y).le
    have hi : y.val = 2 ∨ y.val = 3 := by
      fin_cases y <;> simp_all [referenceOut, referenceRatio]
    simp [rawError, hi]
  have hk := abs_relEntropy_sub_le_of_ratio_near (R := referenceOut (u+d))
    (integerOut_positive B hB p hp hp₁ J)
    (fun y => mul_pos (realQ_pos y)
      ((by norm_num : (0 : ℝ) < 1/3).trans_le (referenceRatio_bounds hr y).1))
    realQ_pos (integerOut_sum B p hp₁ J) (referenceOut_sum (u+d)) realQ_sum
    (fun y => by rw [hQratio y]; exact referenceRatio_bounds hr y)
    (mul_nonneg (by norm_num) (sq_nonneg epsilon))
    (mul_nonneg (by norm_num) (pow_nonneg epsilon_pos.le _)) hnear₁ hnear₂
  rw [referenceOut_relEntropy hr] at hk
  have he := potentialF_linear_error (u := 0) (x := u) (y := u+d)
    (by norm_num [meanInterval]) hu hr
  rw [show u + d - u = d by ring, sub_zero] at he
  have hd := meanShift_abs_le p hp hp₁ J
  have hu₁ := currentMean_abs_le p hp hp₁
  have hb : |d| + |u| ≤ 14 := by
    have h := add_le_add hd hu₁
    exact h.trans (by norm_num [epsilon])
  have split_error (a b c z : ℝ) : |a - b - z| = |(a - c) + (c - b - z)| := by
    apply congrArg (fun x : ℝ => |x|)
    ring
  calc
    _ = |(relEntropy (integerOut B p J) realQ - potentialF (u+d)) +
        (potentialF (u+d) - potentialF u - potentialFPrime 0*d)| :=
      split_error (relEntropy (integerOut B p J) realQ) (potentialF u)
        (potentialF (u+d)) (potentialFPrime 0*d)
    _ ≤ _ + _ := abs_add_le ..
    _ ≤ (6*(14*epsilon^2)^2+4*(13*epsilon^4)) +
        (2*epsilon^2*14*(14*epsilon^2)) := by
      apply add_le_add hk (he.trans _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb
        (mul_nonneg (by norm_num) (sq_nonneg _))) hd (abs_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith only [pow_nonneg epsilon_pos.le 4]

noncomputable def nextMeanNumerator (B : Fin 2 → Matrix State State ℚ)
    (p : State → ℝ) (J : Table) (y : Output) : ℝ :=
  realQ y * tableMean p (fun st => label st.2 * cellRatio B J y st)

noncomputable def nextMeanApprox (p : State → ℝ) (J : Table) (y : Output) : ℝ :=
  realQ y * (epsilon^2 * outputSign y * jNextCrossMoment p J)

noncomputable def integerNextMean (B : Fin 2 → Matrix State State ℚ)
    (p : State → ℝ) (J : Table) (y : Output) : ℝ :=
  nextMeanNumerator B p J y / integerOut B p J y

theorem nextMeanNumerator_bound (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) (y : Output) :
    |nextMeanNumerator B p J y - nextMeanApprox p J y| ≤ realQ y * (208 * epsilon^3) := by
  let f (st : State × State) : ℝ := label st.2 *
    (cellRatio B J y st - referenceRatio (label st.1) y -
      epsilon^2 * outputSign y * label (J st.1 st.2))
  have hcell (st : State × State) : |f st| ≤ 208 * epsilon^3 := by
    unfold f
    rw [abs_mul]
    calc
      _ ≤ 13 * (16 * epsilon^3) := mul_le_mul (label_abs_le _) 
        (cellRatio_delta_error B hB J y st) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have he (st : State × State) : f st = label st.2 * cellRatio B J y st -
      referenceRatio (label st.1) y * label st.2 -
      (epsilon^2 * outputSign y) * (label st.2 * label (J st.1 st.2)) := by
    unfold f
    ring
  have hav : weightedMean (tableWeight p) f =
      tableMean p (fun st => label st.2 * cellRatio B J y st) -
      (epsilon^2 * outputSign y) * jNextCrossMoment p J := by
    rw [funext he, weightedMean_sub, weightedMean_sub, weightedMean_const_mul]
    rw [show weightedMean (tableWeight p)
      (fun st => referenceRatio (label st.1) y * label st.2) = 0 from
        tableMean_next_cancel p (fun s => referenceRatio (label s) y), sub_zero]
    rfl
  unfold nextMeanNumerator nextMeanApprox
  rw [← mul_sub, abs_mul, abs_of_pos (realQ_pos y), ← hav]
  exact mul_le_mul_of_nonneg_left
    (abs_weightedMean_le_const _ (tableWeight_nonneg hp) (tableWeight_sum hp₁) hcell)
    (realQ_pos y).le

theorem outputSign_abs_le (y : Output) : |outputSign y| ≤ 1 := by
  fin_cases y <;> norm_num [outputSign]

theorem jNextCrossMoment_abs_le (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) : |jNextCrossMoment p J| ≤ 169 := by
  unfold jNextCrossMoment tableMean
  apply abs_weightedMean_le_const _ (tableWeight_nonneg hp) (tableWeight_sum hp₁)
  intro st
  rw [abs_mul]
  have hm := mul_le_mul (label_abs_le st.2) (label_abs_le (J st.1 st.2))
    (abs_nonneg (label (J st.1 st.2))) (show (0 : ℝ) ≤ 13 by norm_num)
  nlinarith only [hm]

theorem integerNextMean_abs_le (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) (y : Output) :
    |integerNextMean B p J y| ≤ 1024 * epsilon^2 := by
  have h₁ := nextMeanNumerator_bound B hB p hp hp₁ J y
  have h₂ : |nextMeanApprox p J y| ≤ realQ y * (epsilon^2 * 169) := by
    unfold nextMeanApprox
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (realQ_pos y),
      abs_of_nonneg (sq_nonneg epsilon)]
    apply mul_le_mul_of_nonneg_left _ (realQ_pos y).le
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left (outputSign_abs_le y) (sq_nonneg epsilon))
      (jNextCrossMoment_abs_le p hp hp₁ J) (abs_nonneg _)
      (mul_nonneg (sq_nonneg epsilon) (by norm_num))
    simpa only [mul_one] using hm
  have h₃ := abs_add_le (nextMeanNumerator B p J y - nextMeanApprox p J y)
    (nextMeanApprox p J y)
  rw [sub_add_cancel] at h₃
  have h₄ : |nextMeanNumerator B p J y| ≤ realQ y * (208 * epsilon^3 + epsilon^2 * 169) := by
    linarith only [h₁, h₂, h₃]
  have hP := integerOut_positive B hB p hp hp₁ J y
  unfold integerNextMean
  rw [abs_div, abs_of_pos hP]
  apply (div_le_iff₀ hP).2
  apply h₄.trans
  have hcoef : 208*epsilon^3+epsilon^2*169 ≤ 1024*epsilon^2/3 := by norm_num [epsilon]
  have hstep := mul_le_mul_of_nonneg_left hcoef (realQ_pos y).le
  have hreach := mul_le_mul_of_nonneg_left (integerOut_lower B hB p hp hp₁ J y)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024) (sq_nonneg epsilon))
  nlinarith only [hstep, hreach]

private theorem posPart_compare (a b : ℝ) : max 0 a ≤ max 0 b + |a-b| := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
  · have ha := le_abs_self (a-b)
    have hb := le_max_right 0 b
    linarith

theorem nextMeanApprox_posSum (p : State → ℝ) (J : Table) :
    (∑ y, max 0 (nextMeanApprox p J y)) = epsilon^2 * |jNextCrossMoment p J| / 4 := by
  have hq (y : Output) : 0 ≤ realQ y * epsilon^2 :=
    mul_nonneg (realQ_pos y).le (sq_nonneg _)
  have he (y : Output) : nextMeanApprox p J y =
      (realQ y * epsilon^2) * (outputSign y * jNextCrossMoment p J) := by
    unfold nextMeanApprox
    ring
  have hm (y : Output) : max 0 (nextMeanApprox p J y) =
      (realQ y * epsilon^2) * max 0 (outputSign y * jNextCrossMoment p J) := by
    rw [he, mul_max_of_nonneg _ _ (hq y), mul_zero]
  simp only [hm]
  norm_num [Fin.sum_univ_succ, realQ, Q, outputSign]
  rcases le_total 0 (jNextCrossMoment p J) with h | h
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    ring

theorem nextMeanNumerator_posSum_le (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    (∑ y, max 0 (nextMeanNumerator B p J y)) ≤
      epsilon^2 * |jNextCrossMoment p J| / 4 + 208 * epsilon^3 := by
  calc
    _ ≤ ∑ y, (max 0 (nextMeanApprox p J y) + realQ y * (208 * epsilon^3)) := by
      refine Finset.sum_le_sum fun y _ => (posPart_compare
        (nextMeanNumerator B p J y) (nextMeanApprox p J y)).trans ?_
      exact add_le_add le_rfl (nextMeanNumerator_bound B hB p hp hp₁ J y)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, realQ_sum, one_mul,
        nextMeanApprox_posSum]

noncomputable def basePotential (u : ℝ) : ℝ := potentialF (max 0 u)

theorem basePotential_eq_max {u : ℝ} (hu : u ∈ meanInterval) :
    basePotential u = max (potentialF 0) (potentialF u) := by
  have hz : (0 : ℝ) ∈ meanInterval := by norm_num [meanInterval]
  unfold basePotential
  rcases le_total 0 u with h | h
  · rw [max_eq_right h, max_eq_right (potentialF_strictMono.monotoneOn hz hu h)]
  · rw [max_eq_left h, max_eq_left (potentialF_strictMono.monotoneOn hu hz h)]

theorem integer_nextPotential_upper (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    (∑ y, integerOut B p J y * basePotential (integerNextMean B p J y)) ≤
      potentialF 0 + potentialFPrime 0 * (epsilon^2 * |jNextCrossMoment p J| / 4) +
        105 * epsilon^4 := by
  have hz : (0 : ℝ) ∈ meanInterval := by norm_num [meanInterval]
  have hF₀ := potentialFPrime_bounds hz
  have hF₀_nonneg : 0 ≤ potentialFPrime 0 := (div_nonneg epsilon_pos.le (by norm_num)).trans hF₀.1
  have hP := integerOut_positive B hB p hp hp₁ J
  have hterm (y : Output) :
      integerOut B p J y * basePotential (integerNextMean B p J y) ≤
        integerOut B p J y * (potentialF 0 + epsilon^4) +
        potentialFPrime 0 * max 0 (nextMeanNumerator B p J y) := by
    let m := max 0 (integerNextMean B p J y)
    have hm : 0 ≤ m := le_max_left _ _
    have hm₁ : m ≤ 1024 * epsilon^2 := by
      apply max_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024) (sq_nonneg epsilon))
      exact (le_abs_self _).trans (integerNextMean_abs_le B hB p hp hp₁ J y)
    have hmi : m ∈ meanInterval := ⟨by linarith, hm₁.trans (by norm_num [epsilon])⟩
    have ht := potentialF_linear_error hz hz hmi
    rw [sub_zero, sub_self, abs_zero, add_zero, abs_of_nonneg hm] at ht
    have hb : 2 * epsilon^2*m*m ≤ epsilon^4 := by
      have hmSq : m^2 ≤ (1024*epsilon^2)^2 := pow_le_pow_left₀ hm hm₁ 2
      have he := mul_le_mul_of_nonneg_left hmSq
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg epsilon))
      have hn : 2 * epsilon^2 * (1024 * epsilon^2)^2 ≤ epsilon^4 := by norm_num [epsilon]
      nlinarith only [he, hn]
    have hF : basePotential (integerNextMean B p J y) ≤
        potentialF 0 + epsilon^4 + potentialFPrime 0*m := by
      change potentialF m ≤ _
      have ht' := (le_abs_self _).trans (ht.trans hb)
      linarith only [ht']
    have hmul := mul_le_mul_of_nonneg_left hF (hP y).le
    have hmn : integerOut B p J y * m = max 0 (nextMeanNumerator B p J y) := by
      unfold m integerNextMean
      rw [mul_max_of_nonneg _ _ (hP y).le, mul_zero]
      congr 1
      field_simp [(hP y).ne']
    rw [mul_add, mul_left_comm _ (potentialFPrime 0), hmn] at hmul
    exact hmul
  calc
    _ ≤ ∑ y, (integerOut B p J y * (potentialF 0 + epsilon^4) +
        potentialFPrime 0 * max 0 (nextMeanNumerator B p J y)) :=
      Finset.sum_le_sum fun y _ => hterm y
    _ = potentialF 0 + epsilon^4 +
        potentialFPrime 0 * (∑ y, max 0 (nextMeanNumerator B p J y)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        integerOut_sum B p hp₁ J, one_mul]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left (nextMeanNumerator_posSum_le B hB p hp hp₁ J) hF₀_nonneg
      have h₂ := mul_le_mul_of_nonneg_right hF₀.2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 208) (pow_nonneg epsilon_pos.le 3))
      nlinarith only [h₁, h₂]

noncomputable def baselineC : ℝ :=
  potentialF 0 + (potentialF (58 * epsilon^2) - potentialF 0)/4

theorem baselineC_linear_lower :
    potentialF 0 + potentialFPrime 0 * (58*epsilon^2)/4 - epsilon^4 ≤ baselineC := by
  have hz : (0 : ℝ) ∈ meanInterval := by norm_num [meanInterval]
  have hh : 58 * epsilon^2 ∈ meanInterval := by norm_num [meanInterval, epsilon]
  have he := potentialF_linear_error hz hz hh
  rw [sub_zero, sub_self, abs_zero, add_zero,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 58) (sq_nonneg epsilon))] at he
  have ht := (abs_le.mp he).1
  have hb : 2*epsilon^2*(58*epsilon^2)*(58*epsilon^2) ≤ 4*epsilon^4 := by norm_num [epsilon]
  unfold baselineC
  linarith only [ht, hb]

theorem integer_raw_le (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    relEntropy (integerOut B p J) realQ ≤ potentialF (currentMean p) +
      potentialFPrime 0 * (58 * epsilon^2 / 8) + 2048 * epsilon^4 := by
  have he := (abs_le.mp (integer_raw_linearError B hB p hp hp₁ J)).2
  have hj : 0 ≤ jSecondMoment p J := by
    unfold jSecondMoment tableMean weightedMean
    exact Finset.sum_nonneg fun st _ => mul_nonneg (tableWeight_nonneg hp st) (sq_nonneg _)
  have hmid : meanShift p J ≤ 58 * epsilon^2 / 8 := by
    unfold meanShift
    nlinarith only [mul_nonneg (sq_nonneg epsilon) hj]
  have hF := potentialFPrime_bounds (u := 0) (by norm_num [meanInterval])
  have ht := mul_le_mul_of_nonneg_left hmid ((div_nonneg epsilon_pos.le (by norm_num)).trans hF.1)
  linarith only [he, ht]

theorem integer_nonfeedback_slack (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) :
    relEntropy (integerOut B p J) realQ - potentialF (currentMean p) +
      potentialF 0 + 2^22 * epsilon^6 < baselineC := by
  have hr := integer_raw_le B hB p hp hp₁ J
  have hb := baselineC_linear_lower
  have hF := (potentialFPrime_bounds (u := 0) (by norm_num [meanInterval])).1
  have hpen := mul_le_mul_of_nonneg_right hF
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 58) (sq_nonneg epsilon)) (by norm_num : (0 : ℝ) ≤ 8))
  have hc : (2049 : ℝ)*epsilon^4 + 2^22*epsilon^6 <
      epsilon/4 * (58*epsilon^2/8) := by norm_num [epsilon]
  linarith only [hr, hb, hpen, hc]

theorem incorrect_integer_strictGap (B : Fin 2 → Matrix State State ℚ)
    (hB : ∀ i j s, |B i j s| ≤ eps^4) (p : State → ℝ) (hp : ∀ s, 1/126 ≤ p s)
    (hp₁ : ∑ s, p s = 1) (J : Table) (hne : ∃ s t, J s t ≠ t) :
    relEntropy (integerOut B p J) realQ +
      (∑ y, integerOut B p J y * basePotential (integerNextMean B p J y)) -
      basePotential (currentMean p) < baselineC - epsilon^5 := by
  have hp₀ : ∀ s, 0 ≤ p s := fun s => (by norm_num : (0 : ℝ) ≤ 1/126).trans (hp s)
  have hz : (0 : ℝ) ∈ meanInterval := by norm_num [meanInterval]
  have hF := potentialFPrime_bounds hz
  have hfp : 0 ≤ potentialFPrime 0 := (div_nonneg epsilon_pos.le (by norm_num)).trans hF.1
  have hraw := (abs_le.mp (integer_raw_linearError B hB p hp₀ hp₁ J)).2
  have hnext := integer_nextPotential_upper B hB p hp₀ hp₁ J
  have hbase := baselineC_linear_lower
  have hcur : potentialF (currentMean p) ≤ basePotential (currentMean p) := by
    rw [basePotential_eq_max (currentMean_mem p hp₀ hp₁)]
    exact le_max_right _ _
  have hm := tableMean_mismatch hp J hne
  rw [tableMean_completeSquare hp₁ J] at hm
  change 1/(6*21^2 : ℝ) ≤ jSecondMoment p J + 58 - 2*|jNextCrossMoment p J| at hm
  have hfactor : (0 : ℝ) ≤ potentialFPrime 0 * epsilon^2 / 8 :=
    div_nonneg (mul_nonneg hfp (sq_nonneg epsilon)) (by norm_num)
  have hpen := mul_le_mul_of_nonneg_left hm hfactor
  have hnum := mul_le_mul_of_nonneg_right hF.1
    (div_nonneg (div_nonneg (sq_nonneg epsilon) (by norm_num : (0 : ℝ) ≤ 8))
      (by norm_num : (0 : ℝ) ≤ 6*21^2))
  have herr : (2154 : ℝ)*epsilon^4 + epsilon^5 <
      (epsilon / 4) * ((epsilon^2 / 8)/(6*21^2)) := by norm_num [epsilon]
  unfold meanShift at hraw
  linarith only [hraw, hnext, hbase, hcur, hpen, hnum, herr]

def integerTable (J : Table) : InputTable := fun s t => .inr (J s t)

theorem integerOut_eq_outputMass (B : Matrices) (p : Belief) (J : Table) (y : Output) :
    integerOut B (fun s => (p s : ℝ)) J y = outputMass B p (integerTable J) y := by
  unfold integerOut tableMean weightedMean outputMass joint
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := cellRatio_transition B J y (s,t)
  change _ = (p s : ℝ) * (transition B (.inr (J s t)) s y : ℝ) / 21
  rw [← h]
  unfold tableWeight
  ring

theorem currentMean_eq_mean (p : Belief) : currentMean (fun s => (p s : ℝ)) = mean p := by
  unfold currentMean weightedMean mean
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [label, mul_comm]

theorem nextMeanNumerator_eq_weighted_posterior {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (J : Table) (y : Output) :
    nextMeanNumerator B (fun s => (p s : ℝ)) J y =
      (outputMass B p (integerTable J) y : ℝ) *
        (mean (posterior B p (integerTable J) y) : ℝ) := by
  have hr : outputMass B p (integerTable J) y * mean (posterior B p (integerTable J) y) =
      ∑ t, stateLabel t * joint B p (integerTable J) y t := by
    simp only [mean, Finset.mul_sum]
    simp_rw [mul_left_comm (outputMass B p (integerTable J) y) (stateLabel _),
      posterior_weighted_eq_joint hB hp]
  rw [← Rat.cast_mul, hr]
  unfold nextMeanNumerator tableMean weightedMean joint
  push_cast
  simp only [Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := cellRatio_transition B J y (s,t)
  change _ = label t * ((p s : ℝ) * (transition B (.inr (J s t)) s y : ℝ) / 21)
  rw [← h]
  unfold tableWeight
  ring

theorem integerNextMean_eq_posterior_mean {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (J : Table) (y : Output) :
    integerNextMean B (fun s => (p s : ℝ)) J y =
      mean (posterior B p (integerTable J) y) := by
  have hP : 0 < (outputMass B p (integerTable J) y : ℝ) := by
    exact_mod_cast outputMass_pos hB hp (integerTable J) y
  rw [integerNextMean, integerOut_eq_outputMass,
    nextMeanNumerator_eq_weighted_posterior hB hp J y]
  exact mul_div_cancel_left₀ _ hP.ne'

theorem incorrect_integer_strictGap_posterior {B : Matrices} (hB : MatrixConditions B)
    {p : Belief} (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s)
    (J : Table) (hne : ∃ s t, J s t ≠ t) :
    relEntropy (fun y => outputMass B p (integerTable J) y) realQ +
      (∑ y, (outputMass B p (integerTable J) y : ℝ) *
        basePotential (mean (posterior B p (integerTable J) y))) -
      basePotential (mean p) < baselineC - epsilon^5 := by
  have hf (s : State) : 1/126 ≤ (p s : ℝ) := by
    simpa using (Rat.cast_le.mpr (hfloor s) : ((1/126 : ℚ) : ℝ) ≤ _)
  have hm : ∑ s, (p s : ℝ) = 1 := by exact_mod_cast hp.mass
  have h := incorrect_integer_strictGap B hB.small _ hf hm J hne
  rw [show integerOut B (fun s => (p s : ℝ)) J =
    fun y => (outputMass B p (integerTable J) y : ℝ) from funext (integerOut_eq_outputMass B p J)] at h
  simpa only [integerOut_eq_outputMass, currentMean_eq_mean, integerNextMean_eq_posterior_mean hB hp]
    using h

end FeedbackGain
