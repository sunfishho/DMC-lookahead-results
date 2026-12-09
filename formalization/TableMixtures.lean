import Posterior
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Analysis.Convex.Jensen

/-! Every stochastic input table is a convex combination of deterministic
tables. We use product weights to prescribe the marginal in each cell. -/

namespace FeedbackGain

section ProductWeights

variable {I X R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [CommSemiring R]

theorem productWeights_sum (k : I → X → R) (hk : ∀ i, ∑ x, k i x = 1) :
    (∑ f : I → X, ∏ i, k i (f i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hk]

theorem productWeights_marginal (k : I → X → R) (hk : ∀ i, ∑ x, k i x = 1)
    (j : I) (g : X → R) :
    (∑ f : I → X, (∏ i, k i (f i)) * g (f j)) = ∑ x, k j x * g x := by
  calc
    _ = ∑ f : I → X, ∏ i, (k i (f i) * if i = j then g (f i) else 1) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ i, ∑ x, (k i x * if i = j then g x else 1) :=
      (Fintype.prod_sum (κ := fun _ : I => X)
        (fun i x => k i x * if i = j then g x else 1)).symm
    _ = _ := by
      have h (i : I) : (∑ x, k i x * if i = j then g x else 1) =
          if i = j then (∑ x, k i x * g x) else 1 := by
        by_cases hi : i = j
        · subst i
          simp
        · simp [hi, hk]
      simp only [h, Fintype.prod_ite_eq']

theorem productWeights_expectation {J : Type*} [Fintype J]
    (k : I → X → R) (hk : ∀ i, ∑ x, k i x = 1)
    (cell : J → I) (w : J → R) (g : J → X → R) :
    (∑ j, w j * ∑ x, k (cell j) x * g j x) =
      ∑ f : I → X, (∏ i, k i (f i)) * ∑ j, w j * g j (f (cell j)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (I → X)))]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = w j * (∑ x, k (cell j) x * g j x) := Finset.mul_sum _ _ _
      |>.symm
    _ = w j * (∑ f : I → X, (∏ i, k i (f i)) * g j (f (cell j))) := by
      rw [productWeights_marginal k hk]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      exact mul_left_comm _ _ _

end ProductWeights

abbrev Cell := State × State
abbrev TableChoice := Cell → Input
abbrev StochasticTable := Cell → Input → ℚ

def tableMixWeight (k : StochasticTable) (f : TableChoice) : ℚ := ∏ j, k j (f j)

def mixedJoint (B : Matrices) (p : Belief) (k : StochasticTable)
    (y : Output) (t : State) : ℚ :=
  (∑ s, p s * ∑ x, k (s,t) x * transition B x s y)/21

theorem mixedJoint_eq (B : Matrices) (p : Belief) (k : StochasticTable)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) (t : State) :
    mixedJoint B p k y t =
      ∑ f : TableChoice, tableMixWeight k f * joint B p (fun s t => f (s,t)) y t := by
  simp only [mixedJoint, joint, ← mul_div_assoc, ← Finset.sum_div, tableMixWeight]
  exact congrArg (fun z : ℚ => z / 21)
    (productWeights_expectation k hk (fun s => (s, t)) p (fun s x => transition B x s y))

theorem tableMixWeight_nonneg (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (f : TableChoice) : 0 ≤ tableMixWeight k f :=
  Finset.prod_nonneg fun j _ => hn j (f j)

theorem tableMixWeight_sum (k : StochasticTable) (hk : ∀ j, ∑ x, k j x = 1) :
    (∑ f : TableChoice, tableMixWeight k f) = 1 :=
  productWeights_sum k hk

def mixedOutputMass (B : Matrices) (p : Belief) (k : StochasticTable) (y : Output) : ℚ :=
  ∑ t, mixedJoint B p k y t

def mixedPosterior (B : Matrices) (p : Belief) (k : StochasticTable) (y : Output) : Belief :=
  fun t => mixedJoint B p k y t / mixedOutputMass B p k y

theorem mixedOutputMass_eq (B : Matrices) (p : Belief) (k : StochasticTable)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) :
    mixedOutputMass B p k y =
      ∑ f : TableChoice, tableMixWeight k f * outputMass B p (fun s t => f (s,t)) y := by
  simp only [mixedOutputMass, mixedJoint_eq B p k hk, outputMass, Finset.mul_sum]
  exact Finset.sum_comm

theorem mixedOutputMass_pos {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) :
    0 < mixedOutputMass B p k y := by
  have h : Q y / 3 ≤ mixedOutputMass B p k y := by
    rw [mixedOutputMass_eq B p k hk]
    calc
      _ = ∑ f : TableChoice, tableMixWeight k f * (Q y / 3) := by
        rw [← Finset.sum_mul, tableMixWeight_sum k hk, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (outputMass_bounds hB hp (fun s t => f (s,t)) y).1
          (tableMixWeight_nonneg k hn f)
  exact (div_pos (Q_pos y) (by norm_num)).trans_le h

def posteriorTableWeight (B : Matrices) (p : Belief) (k : StochasticTable)
    (y : Output) (f : TableChoice) : ℚ :=
  (tableMixWeight k f * outputMass B p (fun s t => f (s,t)) y) / mixedOutputMass B p k y

theorem posteriorTableWeight_nonneg {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) (f : TableChoice) :
    0 ≤ posteriorTableWeight B p k y f :=
  div_nonneg (mul_nonneg (tableMixWeight_nonneg k hn f) (outputMass_pos hB hp _ _).le)
    (mixedOutputMass_pos hB hp k hn hk y).le

theorem posteriorTableWeight_sum {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) :
    (∑ f : TableChoice, posteriorTableWeight B p k y f) = 1 := by
  unfold posteriorTableWeight
  rw [← Finset.sum_div, ← mixedOutputMass_eq B p k hk, div_self
    (mixedOutputMass_pos hB hp k hn hk y).ne']

theorem mixedPosterior_eq {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hk : ∀ j, ∑ x, k j x = 1) (y : Output)
    (t : State) :
    mixedPosterior B p k y t =
      ∑ f : TableChoice, posteriorTableWeight B p k y f *
        posterior B p (fun s t => f (s,t)) y t := by
  rw [mixedPosterior, mixedJoint_eq B p k hk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  rw [posteriorTableWeight, div_mul_eq_mul_div, mul_assoc, posterior_weighted_eq_joint hB hp]

theorem mixedPosterior_floor {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) (t : State) :
    1/126 ≤ mixedPosterior B p k y t := by
  rw [mixedPosterior_eq hB hp k hk]
  calc
    _ = ∑ f : TableChoice, posteriorTableWeight B p k y f * (1/126) := by
      rw [← Finset.sum_mul, posteriorTableWeight_sum hB hp k hn hk y, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_left (posterior_floor hB hp _ _ _)
        (posteriorTableWeight_nonneg hB hp k hn hk _ _)

theorem mixedPosterior_isBelief {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) : IsBelief (mixedPosterior B p k y) := by
  constructor
  · intro t
    exact le_trans (by norm_num) (mixedPosterior_floor hB hp k hn hk y t)
  · unfold mixedPosterior
    rw [← Finset.sum_div]
    exact div_self (mixedOutputMass_pos hB hp k hn hk y).ne'

theorem mixedPosterior_perspective_le {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1) (y : Output) {U : Set Belief} {φ : Belief → ℝ}
    (hφ : ConvexOn ℚ U φ)
    (hU : ∀ f : TableChoice, posterior B p (fun s t => f (s,t)) y ∈ U) :
    (mixedOutputMass B p k y : ℝ) * φ (mixedPosterior B p k y) ≤
      ∑ f : TableChoice, (tableMixWeight k f : ℝ) *
        ((outputMass B p (fun s t => f (s,t)) y : ℝ) * φ (posterior B p (fun s t => f (s,t)) y)) := by
  let w := posteriorTableWeight B p k y
  let z (f : TableChoice) := posterior B p (fun s t => f (s,t)) y
  have hpos : 0 < (mixedOutputMass B p k y : ℝ) := by
    exact_mod_cast mixedOutputMass_pos hB hp k hn hk y
  have he : mixedPosterior B p k y = ∑ f : TableChoice, w f • z f := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, z]
    exact mixedPosterior_eq hB hp k hk y t
  letI : IsStrictOrderedModule ℚ ℝ := {
    smul_lt_smul_of_pos_left a ha b c h := by
      simpa only [Rat.smul_def] using mul_lt_mul_of_pos_left h (Rat.cast_pos.mpr ha)
    smul_lt_smul_of_pos_right b hb a c h := by
      simpa only [Rat.smul_def] using mul_lt_mul_of_pos_right (Rat.cast_lt.mpr h) hb }
  have hj := hφ.map_sum_le (t := Finset.univ) (w := w) (p := z)
    (fun f _ => posteriorTableWeight_nonneg hB hp k hn hk y f)
    (posteriorTableWeight_sum hB hp k hn hk y) (fun f _ => hU f)
  rw [← he] at hj
  refine (mul_le_mul_of_nonneg_left hj hpos.le).trans_eq ?_
  simp only [Rat.smul_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold w posteriorTableWeight z
  push_cast
  field_simp


/-- Jensen's inequality for a posterior conditioned on an event. Each mixing
weight is multiplied by the event mass of its component before normalization. -/
theorem convexOn_weighted_posterior_le {I E : Type*} [Fintype I] [AddCommGroup E]
    [Module ℝ E] {U : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ U φ)
    (w m : I → ℝ) (x : I → E) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, x i ∈ U) (M : ℝ) (hM : ∑ i, w i * m i = M) (hp : 0 < M) :
    M * φ (∑ i, ((w i * m i) / M) • x i) ≤ ∑ i, w i * (m i * φ (x i)) := by
  have hsum : (∑ i, (w i * m i) / M) = 1 := by
    rw [← Finset.sum_div, hM, div_self hp.ne']
  have hj := hφ.map_sum_le (t := Finset.univ) (w := fun i => w i * m i / M) (p := x)
    (fun i _ => div_nonneg (mul_nonneg (hw i) (hm i)) hp.le) hsum (fun i _ => hx i)
  refine (mul_le_mul_of_nonneg_left hj hp.le).trans_eq ?_
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

end FeedbackGain
