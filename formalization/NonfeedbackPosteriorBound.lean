import Posterior
import BoundsAnalysis
import BoundsKL
import MixedBounds

set_option maxRecDepth 6000

/-! Potential estimates after revealing the current state to the decoder
in the nonfeedback converse. -/

namespace FeedbackGain

open scoped BigOperators

def pointBelief (s : State) : Belief := fun t => if t = s then 1 else 0

theorem pointBelief_isBelief (s : State) : IsBelief (pointBelief s) := by
  constructor
  · intro t
    unfold pointBelief
    split <;> norm_num
  · simp [pointBelief]

private def fixedReferenceRatio (s : State) : Output → ℚ :=
  ![1,1,3/2+eps*stateLabel s,1/2-eps*stateLabel s,1,1]

private theorem fixed_ratio_near' (j s b₁ b₂ z : ℚ)
    (hj : |j| ≤ 13) (hb₁ : |b₁| ≤ eps^4) (hb₂ : |b₂| ≤ eps^4)
    (hz : z = 0 ∨ z = 1) (y : Output) :
    |integerRatios j s b₁ b₂ z y - (![1,1,3/2+eps*s,1/2-eps*s,1,1] : Output → ℚ) y| ≤
      14 * eps^2 := by
  rw [abs_le] at hj hb₁ hb₂ ⊢
  have hjlo : 0 ≤ 13+j := by linarith [hj.1]
  have hjhi : 0 ≤ 13-j := by linarith [hj.2]
  have hj2 : j^2 ≤ 169 := by nlinarith [mul_nonneg hjhi hjlo]
  rcases hz with rfl | rfl <;> fin_cases y <;>
    norm_num [integerRatios, eps] at * <;> constructor <;>
    linarith [hj.1, hj.2, hb₁.1, hb₁.2, hb₂.1, hb₂.2, sq_nonneg j]

private theorem fixed_ratio_near {B : Matrices} (hB : MatrixConditions B)
    (j s : State) (y : Output) :
    |transition B (.inr j) s y / Q y - fixedReferenceRatio s y| ≤ 14 * eps^2 := by
  unfold transition
  rw [mul_div_cancel_left₀ _ (Q_pos y).ne']
  exact fixed_ratio_near' _ _ _ _ _ (stateLabel_abs_le j)
    (hB.small 0 j s) (hB.small 1 j s) (by split <;> simp) y

private theorem fixed_joint (B : Matrices) (J : State → State → State)
    (s : State) (y : Output) (t : State) :
    joint B (pointBelief s) (fun s t => .inr (J s t)) y t =
      transition B (.inr (J s t)) s y / 21 := by
  simp [joint, pointBelief, ite_mul]

/-- Posterior mean after the present state is given as side information. -/
theorem fixed_integer_posterior_mean_bound {B : Matrices} (hB : MatrixConditions B)
    (J : State → State → State) (s : State) (y : Output) :
    |mean (posterior B (pointBelief s) (fun s t => .inr (J s t)) y)| ≤ 546*eps^2 := by
  let f : InputTable := fun s t => .inr (J s t)
  let m := outputMass B (pointBelief s) f y
  let p' := posterior B (pointBelief s) f y
  let q := Q y
  let r := fixedReferenceRatio s y
  have hp := pointBelief_isBelief s
  have hq : 0 < q := Q_pos y
  have hm : 0 < m := outputMass_pos hB hp f y
  have hlo : q/3 ≤ m := (outputMass_bounds hB hp f y).1
  have hL (t : State) :
      |stateLabel t * (transition B (.inr (J s t)) s y - q*r)| ≤ 182*eps^2*q := by
    have he : transition B (.inr (J s t)) s y - q*r =
        (transition B (.inr (J s t)) s y / q - r)*q := by field_simp [hq.ne']
    rw [he, abs_mul, abs_mul, abs_of_pos hq, ← mul_assoc]
    have hh := mul_le_mul (stateLabel_abs_le t) (fixed_ratio_near hB (J s t) s y)
      (abs_nonneg _) (by norm_num : (0:ℚ) ≤ 13)
    have hl := mul_le_mul_of_nonneg_right hh hq.le
    linarith only [hl]
  have he : m * mean p' = (∑ t, stateLabel t *
        (transition B (.inr (J s t)) s y - q*r)) / 21 := by
    simp only [mean, Finset.mul_sum]
    have hh (t : State) : m * (stateLabel t * p' t) =
        stateLabel t * transition B (.inr (J s t)) s y / 21 := by
      rw [mul_left_comm, show m * p' t = joint B (pointBelief s) f y t from
        posterior_weighted_eq_joint hB hp f y t, fixed_joint]
      ring
    simp_rw [hh, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, state_moments.1, zero_mul, sub_zero]
  have habs : |m * mean p'| ≤ 182*eps^2*q := by
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 21)]
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 21)).2
    calc
      _ ≤ ∑ t, |stateLabel t *
          (transition B (.inr (J s t)) s y - q*r)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _t : State, 182*eps^2*q := Finset.sum_le_sum (fun t _ => hL t)
      _ = _ := by norm_num; ring
  rw [abs_mul, abs_of_pos hm] at habs
  have hc := mul_le_mul_of_nonneg_right hlo (abs_nonneg (mean p'))
  apply (mul_le_mul_iff_left₀ (div_pos hq (by norm_num : (0:ℚ) < 3))).mp
  change |mean p'| * (q / 3) ≤ (546 * eps^2) * (q / 3)
  linarith only [hc, habs]

private theorem nf_mean_mem_interval {p : Belief} (hp : IsBelief p) :
    (mean p : ℝ) ∈ meanInterval := by
  have hl (s : State) := (abs_le.mp (stateLabel_abs_le s)).1
  have hr (s : State) := (abs_le.mp (stateLabel_abs_le s)).2
  have hL : (∑ s, (-13 : ℚ) * p s) ≤ mean p :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hl s) (hp.nonneg s)
  have hR : mean p ≤ ∑ s, (13 : ℚ) * p s :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hr s) (hp.nonneg s)
  simp only [← Finset.mul_sum, hp.mass, mul_one] at hL hR
  have hL' : (-13 : ℝ) ≤ (mean p : ℝ) := by exact_mod_cast hL
  have hR' : (mean p : ℝ) ≤ (13 : ℝ) := by exact_mod_cast hR
  exact ⟨by linarith, by linarith⟩

/-- For an integer-only table, revealing the current state costs at most a
sixth-order correction in the expected next potential. -/
theorem fixed_integer_expected_F_bound {B : Matrices} (hB : MatrixConditions B)
    (J : State → State → State) (s : State) :
    (∑ y, (outputMass B (pointBelief s) (fun s t => .inr (J s t)) y : ℝ) *
      potentialF (mean (posterior B (pointBelief s) (fun s t => .inr (J s t)) y))) ≤
        potentialF 0 + 2^22*epsilon^6 := by
  let f : InputTable := fun s t => .inr (J s t)
  let p := pointBelief s
  let w (y : Output) : ℝ := outputMass B p f y
  let u (y : Output) : ℝ := mean (posterior B p f y)
  let E : ℝ := 2^22*epsilon^6
  change (∑ y, w y * potentialF (u y)) ≤ potentialF 0 + E
  have hp : IsBelief p := pointBelief_isBelief s
  have h0 : (0:ℝ) ∈ meanInterval := by constructor <;> norm_num
  have hu (y : Output) : u y ∈ meanInterval :=
    nf_mean_mem_interval (posterior_isBelief hB hp f y)
  have hsum : ∑ y, w y = 1 := by
    dsimp [w]
    exact_mod_cast sum_outputMass (B := B) hp f
  have hmean : ∑ y, w y * u y = 0 := by
    dsimp [w, u]
    exact_mod_cast weighted_mean_eq_zero hB hp f
  have hbound (y : Output) : |u y| ≤ 546*epsilon^2 := by
    have hh : |u y| ≤ ((546*eps^2 : ℚ) : ℝ) := by
      dsimp [u]
      exact_mod_cast fixed_integer_posterior_mean_bound hB J s y
    simpa [eps, epsilon] using hh
  have hstep (y : Output) : potentialF (u y) ≤ potentialF 0 + potentialFPrime 0 * u y + E := by
    have he := (abs_le.mp (potentialF_linear_error h0 h0 (hu y))).2
    rw [sub_zero, sub_self, abs_zero, add_zero] at he
    have hsq : |u y|^2 ≤ (546*epsilon^2)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound y) _
    have hsc := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*epsilon^2 by positivity)
    have hp6 := pow_nonneg epsilon_pos.le 6
    unfold E
    nlinarith only [he, hsc, hp6]
  calc
    _ ≤ ∑ y, w y * (potentialF 0 + potentialFPrime 0 * u y + E) :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hstep y)
        (by dsimp [w]; exact_mod_cast (outputMass_pos hB hp f y).le))
    _ = _ := by
      simp_rw [mul_add, mul_left_comm _ (potentialFPrime 0)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hmean]
      simp [← Finset.sum_mul, hsum]

/-- Jensen's lower bound for the potential of a next-state posterior. -/
theorem posterior_expected_F_ge_zero {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (f : InputTable) :
    potentialF 0 ≤ ∑ y, (outputMass B p f y : ℝ) * potentialF (mean (posterior B p f y)) := by
  let w (y : Output) : ℝ := outputMass B p f y
  let u (y : Output) : ℝ := mean (posterior B p f y)
  change potentialF 0 ≤ ∑ y, w y * potentialF (u y)
  have hsum : ∑ y, w y = 1 := by
    dsimp [w]
    exact_mod_cast sum_outputMass (B := B) hp f
  have hmean : ∑ y, w y * u y = 0 := by
    dsimp [w, u]
    exact_mod_cast weighted_mean_eq_zero hB hp f
  have hn (y) : 0 ≤ w y := by
    dsimp [w]
    exact_mod_cast (outputMass_pos hB hp f y).le
  have hu (y) : u y ∈ meanInterval := nf_mean_mem_interval (posterior_isBelief hB hp f y)
  have he := potentialF_convex.map_sum_le (t := Finset.univ) (w := w) (p := u)
    (fun y _ => hn y) hsum (fun y _ => hu y)
  simpa only [smul_eq_mul, hmean] using he

/-- The expected potential given that the present state is revealed before
conditioning on the output. -/
noncomputable def nfExpectedF (B : Matrices) (p : Belief) (f : InputTable) : ℝ :=
  ∑ s, (p s : ℝ) * ∑ y, (outputMass B (pointBelief s) f y : ℝ) *
    potentialF (mean (posterior B (pointBelief s) f y))

theorem nfExpectedF_upper {B : Matrices} {p : Belief} (hp : IsBelief p)
    (f : InputTable) (M : ℝ)
    (hb : ∀ s, (∑ y, (outputMass B (pointBelief s) f y : ℝ) *
      potentialF (mean (posterior B (pointBelief s) f y))) ≤ M) :
    nfExpectedF B p f ≤ M := by
  have hmass : ∑ s, (p s : ℝ) = 1 := by exact_mod_cast hp.mass
  unfold nfExpectedF
  calc
    _ ≤ ∑ s, (p s : ℝ) * M :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hb s) (by exact_mod_cast hp.nonneg s))
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

theorem integer_nfExpectedF_le {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (J : State → State → State) :
    nfExpectedF B p (fun s t => .inr (J s t)) ≤ potentialF 0 + 2^22*epsilon^6 :=
  nfExpectedF_upper hp _ _ (fixed_integer_expected_F_bound hB J)

theorem baseline_nfExpectedF_eq {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (b : Bool) : nfExpectedF B p (baseline b) = potentialF 0 := by
  have hmass : ∑ s, (p s : ℝ) = 1 := by exact_mod_cast hp.mass
  have hy (s : State) : (∑ y, (outputMass B (pointBelief s) (baseline b) y : ℝ)) = 1 := by
    exact_mod_cast sum_outputMass (B := B) (pointBelief_isBelief s) (baseline b)
  have he (s : State) : (∑ y, (outputMass B (pointBelief s) (baseline b) y : ℝ) *
      potentialF (mean (posterior B (pointBelief s) (baseline b) y))) = potentialF 0 := by
    simp only [baseline_posterior hB (pointBelief_isBelief s) b, mean_uniform,
      Rat.cast_zero, ← Finset.sum_mul, hy, one_mul]
  simp only [nfExpectedF, he, ← Finset.sum_mul, hmass, one_mul]

private theorem abs_potentialF_mean_sub_le {p : Belief} (hp : IsBelief p) :
    |potentialF (mean p) - potentialF 0| ≤ 7 * epsilon := by
  have h0 : (0 : ℝ) ∈ meanInterval := by constructor <;> norm_num
  have hm := nf_mean_mem_interval hp
  have hb := abs_le.mpr (show -(14 : ℝ) ≤ (mean p : ℝ) ∧ (mean p : ℝ) ≤ 14 from hm)
  calc
    _ ≤ (epsilon/2) * |(mean p : ℝ) - 0| := potentialF_lipschitz h0 hm
    _ = (epsilon/2) * |(mean p : ℝ)| := by rw [sub_zero]
    _ ≤ (epsilon/2)*14 :=
      mul_le_mul_of_nonneg_left hb (div_nonneg epsilon_pos.le (by norm_num))
    _ = _ := by ring

theorem mixed_nfAdjustedBound {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s) (f : InputTable)
    {a b : State × State} (hab : inputType (f a.1 a.2) ≠ inputType (f b.1 b.2)) :
    relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ)) +
      nfExpectedF B p f - potentialF (mean p) ≤ potentialF 0 - 1/2^18 := by
  have hd := mixed_relEntropy_bound hB hp hfloor f hab
  have hlo := (abs_le.mp (abs_potentialF_mean_sub_le hp)).1
  have hhi : nfExpectedF B p f ≤ potentialF 0 + 7 * epsilon := by
    apply nfExpectedF_upper hp
    intro s
    have hh (y : Output) : potentialF (mean (posterior B (pointBelief s) f y)) ≤
        potentialF 0 + 7 * epsilon := by
      have h := (abs_le.mp (abs_potentialF_mean_sub_le
        (posterior_isBelief hB (pointBelief_isBelief s) f y))).2
      linarith only [h]
    have hm : (∑ y, (outputMass B (pointBelief s) f y : ℝ)) = 1 := by
      exact_mod_cast sum_outputMass (B := B) (pointBelief_isBelief s) f
    calc
      _ ≤ ∑ y, (outputMass B (pointBelief s) f y : ℝ) * (potentialF 0 + 7 * epsilon) :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hh y)
          (by exact_mod_cast (outputMass_pos hB (pointBelief_isBelief s) f y).le))
      _ = _ := by rw [← Finset.sum_mul, hm, one_mul]
  norm_num [epsilon] at hd hlo hhi ⊢
  linarith only [hd, hlo, hhi]

end FeedbackGain
