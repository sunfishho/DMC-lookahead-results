import Posterior
import BoundsAnalysis
import BoundsKL

set_option maxRecDepth 6000

/-! Quantitative loss for input tables mixing the three input types. -/

namespace FeedbackGain

open scoped BigOperators

def inputType : Input → Fin 3
  | .inl false => 0
  | .inl true => 1
  | .inr _ => 2

def zeroRowRatios (k : Fin 3) : Output → ℚ :=
  if k = 0 then ![1/2,1/2,1,1,3/2,3/2]
  else if k = 1 then ![3/2,3/2,1,1,1/2,1/2]
  else ![1,1,3/2,1/2,1,1]

private theorem zeroRowRatios_bounds (k : Fin 3) (y : Output) :
    (zeroRowRatios k y : ℝ) ∈ Set.Icc (1/3 : ℝ) 2 := by
  fin_cases k <;> fin_cases y <;> norm_num [zeroRowRatios]

private theorem qReal_pos (y : Output) : 0 < (Q y : ℝ) := by exact_mod_cast Q_pos y

private theorem qReal_sum : ∑ y, (Q y : ℝ) = 1 := by
  norm_num [Q, Fin.sum_univ_succ]

private theorem zeroRowRatios_separated (i j : Fin 3) (hij : i ≠ j) :
    (1/4 : ℝ) ≤ ∑ y, (Q y : ℝ) *
      ((zeroRowRatios i y : ℝ) - (zeroRowRatios j y : ℝ))^2 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [zeroRowRatios, Q, Fin.sum_univ_succ]

private theorem zeroRowRatios_divergence (i : Fin 3) :
    relEntropy (fun y => (Q y : ℝ) * (zeroRowRatios i y : ℝ)) (fun y => (Q y : ℝ)) =
      potentialF 0 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  fin_cases i <;> norm_num [zeroRowRatios, Q, Fin.sum_univ_succ, relEntropy,
    potentialF, bias, Real.binEntropy]
  all_goals
    simp only [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub, h4]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    ring

private theorem integerRatios_zero_near (j s b₁ b₂ z : ℚ)
    (hj : |j| ≤ 13) (hs : |s| ≤ 13)
    (hb₁ : |b₁| ≤ eps^4) (hb₂ : |b₂| ≤ eps^4)
    (hz : z = 0 ∨ z = 1) (y : Output) :
    |integerRatios j s b₁ b₂ z y - zeroRowRatios 2 y| ≤ 14 * eps := by
  rw [abs_le] at hj hs hb₁ hb₂ ⊢
  have hjlo : 0 ≤ 13+j := by linarith [hj.1]
  have hjhi : 0 ≤ 13-j := by linarith [hj.2]
  have hj2 : j^2 ≤ 169 := by nlinarith [mul_nonneg hjhi hjlo]
  rcases hz with rfl | rfl <;> fin_cases y <;>
    norm_num [integerRatios, zeroRowRatios, eps,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at * <;>
    constructor <;>
    linarith [hj.1, hj.2, hs.1, hs.2, hb₁.1, hb₁.2, hb₂.1, hb₂.2, sq_nonneg j]

private theorem transition_near_zeroRowRatios {B : Matrices} (hB : MatrixConditions B)
    (x : Input) (s : State) (y : Output) :
    |(transition B x s y : ℝ) / (Q y : ℝ) - (zeroRowRatios (inputType x) y : ℝ)| ≤
      14 * epsilon := by
  have hQ := (Q_pos y).ne'
  have hr : |transition B x s y / Q y - zeroRowRatios (inputType x) y| ≤ 14 * eps := by
    cases x with
    | inl b =>
      unfold transition
      rw [mul_div_cancel_left₀ _ hQ]
      cases b <;> fin_cases y <;> norm_num [inputType, baselineRatios, zeroRowRatios, eps]
    | inr j =>
      unfold transition
      rw [mul_div_cancel_left₀ _ hQ]
      exact integerRatios_zero_near _ _ _ _ _ (stateLabel_abs_le j) (stateLabel_abs_le s)
        (hB.small 0 j s) (hB.small 1 j s) (by split <;> simp) y
  simpa [eps, epsilon] using (show
     |(transition B x s y : ℝ) / (Q y : ℝ) - (zeroRowRatios (inputType x) y : ℝ)| ≤
         ((14 * eps : ℚ) : ℝ) by exact_mod_cast hr)

private theorem transition_real_ratio_bounds {B : Matrices} (hB : MatrixConditions B)
    (x : Input) (s : State) (y : Output) :
    ((transition B x s y : ℝ) / (Q y : ℝ)) ∈ Set.Icc (1/3 : ℝ) 2 := by
  have ht := transition_bounds B hB.small x s y
  have hlo : (Q y : ℝ) / 3 ≤ (transition B x s y : ℝ) := by exact_mod_cast ht.1
  have hhi : (transition B x s y : ℝ) ≤ 2 * (Q y : ℝ) := by exact_mod_cast ht.2
  exact ⟨(le_div_iff₀ (qReal_pos y)).2 (by linarith),
    (div_le_iff₀ (qReal_pos y)).2 hhi⟩

private theorem average_ratio_bounds {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hws : ∑ k, w k = 1)
    (hx : ∀ k, x k ∈ Set.Icc (1/3 : ℝ) 2) :
    (∑ k, w k * x k) ∈ Set.Icc (1/3 : ℝ) 2 := by
  constructor
  · simpa only [← Finset.sum_mul, hws, one_mul] using
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hx k).1 (hw k))
  · simpa only [← Finset.sum_mul, hws, one_mul] using
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hx k).2 (hw k))

private theorem abs_average_sub_le {ι : Type*} [Fintype ι] {w x z : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hws : ∑ k, w k = 1)
    {b : ℝ} (hb : ∀ k, |x k - z k| ≤ b) :
    |(∑ k, w k * x k) - ∑ k, w k * z k| ≤ b := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ k, |w k * (x k - z k)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k, w k * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (hb k) (hw k)
    _ = _ := by rw [← Finset.sum_mul, hws, one_mul]

private theorem real_output_as_sum {B : Matrices} (p : Belief) (f : InputTable) (y : Output) :
    (outputMass B p f y : ℝ) =
      (Q y : ℝ) * (∑ st : State × State, (p st.1 / 21 : ℝ) *
        ((transition B (f st.1 st.2) st.1 y : ℝ) / (Q y : ℝ))) := by
  unfold outputMass joint
  push_cast
  rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  field_simp [(qReal_pos y).ne']

/-- An input table using two different input types loses a fixed amount in its
one-use divergence relative to the zero-mean baseline. -/
theorem mixed_relEntropy_bound {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s) (f : InputTable)
    {a b : State × State} (hab : inputType (f a.1 a.2) ≠ inputType (f b.1 b.2)) :
    relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ)) ≤
      potentialF 0 - 1 / 84672 + 84 * epsilon := by
  let w (st : State × State) : ℝ := p st.1 / 21
  let x (st : State × State) (y : Output) : ℝ :=
    (transition B (f st.1 st.2) st.1 y : ℝ) / (Q y : ℝ)
  let z (st : State × State) (y : Output) : ℝ := zeroRowRatios (inputType (f st.1 st.2)) y
  let q (y : Output) : ℝ := Q y
  have hw (st : State × State) : 0 ≤ w st := by
    exact div_nonneg (by exact_mod_cast hp.nonneg st.1) (by norm_num)
  have hws : ∑ st, w st = 1 := by
    have hpc : (∑ s : State, (p s : ℝ)) = 1 := by exact_mod_cast hp.mass
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ s : State, (21 : ℝ) * ((p s : ℝ) / 21)) = 1
    simpa only [mul_div_cancel₀ _ (by norm_num : (21:ℝ) ≠ 0)] using hpc
  have hδ (st : State × State) : 1/2646 ≤ w st := by
    have h := hfloor st.1
    have hr' : ((1/126 : ℚ) : ℝ) ≤ (p st.1 : ℝ) := by exact_mod_cast h
    have hr : (1/126 : ℝ) ≤ (p st.1 : ℝ) := by
      push_cast at hr'
      exact hr'
    unfold w
    linarith
  have htype : a ≠ b := fun h => hab (h ▸ rfl)
  have hx (st y) : x st y ∈ Set.Icc (1/3 : ℝ) 2 :=
    transition_real_ratio_bounds hB (f st.1 st.2) st.1 y
  have hz (st y) : z st y ∈ Set.Icc (1/3 : ℝ) 2 :=
    zeroRowRatios_bounds (inputType (f st.1 st.2)) y
  have hmix := relEntropy_mixture_pair_gap w z q hw hws qReal_pos hz htype
    (by norm_num : (0:ℝ) ≤ 1/2646) (hδ a) (hδ b)
  have hrows : (∑ st, w st * relEntropy (fun y => q y * z st y) q) = potentialF 0 := by
    have he (st : State × State) : relEntropy (fun y => q y * z st y) q = potentialF 0 :=
      zeroRowRatios_divergence (inputType (f st.1 st.2))
    rw [show (∑ st, w st * relEntropy (fun y => q y * z st y) q) =
      ∑ st, w st * potentialF 0 by simp only [he], ← Finset.sum_mul, hws, one_mul]
  rw [hrows] at hmix
  have hsep : (1/4 : ℝ) ≤ ∑ y, q y * (z a y - z b y)^2 := zeroRowRatios_separated _ _ hab
  have hcompare := abs_relEntropy_ratio_sub_le q
    (fun y => ∑ st, w st * x st y) (fun y => ∑ st, w st * z st y) qReal_pos
    (fun y => average_ratio_bounds _ _ hw hws (fun st => hx st y))
    (fun y => average_ratio_bounds _ _ hw hws (fun st => hz st y))
  have hdiff (y : Output) :
      |(∑ st, w st * x st y) - ∑ st, w st * z st y| ≤ 14 * epsilon :=
    abs_average_sub_le hw hws (fun st => transition_near_zeroRowRatios hB (f st.1 st.2) st.1 y)
  have herr : (∑ y, q y * |(∑ st, w st * x st y) - ∑ st, w st * z st y|) ≤
      14 * epsilon := by
    have hh := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hdiff y) (qReal_pos y).le)
    rwa [← Finset.sum_mul, (qReal_sum : ∑ y, q y = 1), one_mul] at hh
  have hm : (fun y => (outputMass B p f y : ℝ)) = fun y => q y * ∑ st, w st * x st y :=
    funext (real_output_as_sum p f)
  rw [hm]
  linarith only [hmix, hsep, (abs_le.mp hcompare).2, herr]

/-- The mixed-table loss absorbs a potential whose range is at most
`8 * epsilon`. -/
theorem mixed_adjusted_bound_of_range {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s) (f : InputTable)
    {a b : State × State} (hab : inputType (f a.1 a.2) ≠ inputType (f b.1 b.2))
    (φ : Belief → ℝ) (hlo : potentialF 0 ≤ φ p)
    (hhi : ∀ y, φ (posterior B p f y) ≤ potentialF 0 + 8 * epsilon) :
    relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ)) +
      (∑ y, (outputMass B p f y : ℝ) * φ (posterior B p f y)) - φ p ≤
      potentialF 0 - 1 / 2^18 := by
  have hd := mixed_relEntropy_bound hB hp hfloor f hab
  have hsum : (∑ y, (outputMass B p f y : ℝ)) = 1 := by
    exact_mod_cast sum_outputMass (B := B) hp f
  have he : (∑ y, (outputMass B p f y : ℝ) * φ (posterior B p f y)) ≤
      potentialF 0 + 8 * epsilon := by
    calc
      _ ≤ ∑ y, (outputMass B p f y : ℝ) * (potentialF 0 + 8 * epsilon) :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hhi y)
          (by exact_mod_cast (outputMass_pos hB hp f y).le))
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  norm_num [epsilon] at hd he ⊢
  linarith only [hd, he, hlo]

private theorem mixed_mean_mem_interval {p : Belief} (hp : IsBelief p) :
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

theorem mixed_potential_bound {p : Belief} (hp : IsBelief p) :
    max (potentialF 0) (potentialF (mean p)) ≤ potentialF 0 + 7 * epsilon := by
  have hm := mixed_mean_mem_interval hp
  have h0 : (0 : ℝ) ∈ meanInterval := by constructor <;> norm_num
  have h := (abs_le.mp (potentialF_lipschitz h0 hm)).2
  rw [sub_zero] at h
  have hmabs : |(mean p : ℝ)| ≤ 14 := abs_le.mpr hm
  have hm' := mul_le_mul_of_nonneg_left hmabs
    (show 0 ≤ epsilon / 2 by exact div_nonneg epsilon_pos.le (by norm_num))
  have he := epsilon_pos
  exact max_le (by linarith only [he]) (by linarith only [h, hm'])

/-- The raw and potential-adjusted bounds for a table using two input types. -/
theorem mixed_oneUse_bounds {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (hfloor : ∀ s, 1/126 ≤ p s) (f : InputTable)
    {a b : State × State} (hab : inputType (f a.1 a.2) ≠ inputType (f b.1 b.2)) :
    relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ)) ≤
      potentialF 0 - 1 / 2^18 ∧
    relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ)) +
      (∑ y, (outputMass B p f y : ℝ) *
        max (potentialF 0) (potentialF (mean (posterior B p f y)))) -
      max (potentialF 0) (potentialF (mean p)) ≤
      potentialF 0 - 1 / 2^18 := by
  constructor
  · have h := mixed_relEntropy_bound hB hp hfloor f hab
    norm_num [epsilon] at h ⊢
    linarith only [h]
  · apply mixed_adjusted_bound_of_range hB hp hfloor f hab
      (fun p => max (potentialF 0) (potentialF (mean p))) (le_max_left _ _)
    intro y
    exact (mixed_potential_bound (posterior_isBelief hB hp f y)).trans
      (by linarith only [epsilon_pos])

theorem inputTable_cases (f : InputTable) :
    (∃ b, f = baseline b) ∨ (∃ J : State → State → State, ∀ s t, f s t = .inr (J s t)) ∨
      ∃ a b : State × State, inputType (f a.1 a.2) ≠ inputType (f b.1 b.2) := by
  classical
  by_cases he : ∃ a b : State × State, inputType (f a.1 a.2) ≠ inputType (f b.1 b.2)
  · exact Or.inr (Or.inr he)
  have hh (s t : State) : inputType (f s t) = inputType (f 0 0) := by
    by_contra h
    exact he ⟨(s,t), (0,0), h⟩
  cases hh₀ : f 0 0 with
  | inl b =>
    refine Or.inl ⟨b, ?_⟩
    funext s t
    have h := hh s t
    rw [hh₀] at h
    cases hv : f s t with
    | inl b' => cases b <;> cases b' <;> simp [inputType, hv, baseline] at h ⊢
    | inr j => cases b <;> simp [inputType, hv] at h
  | inr j =>
    refine Or.inr (Or.inl ⟨fun s t => Sum.elim (fun _ => 0) id (f s t), ?_⟩)
    intro s t
    have h := hh s t
    rw [hh₀] at h
    cases hv : f s t with
    | inl b => cases b <;> simp [inputType, hv] at h
    | inr j => simp [hv]

end FeedbackGain
