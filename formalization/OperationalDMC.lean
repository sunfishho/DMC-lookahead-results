import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Random coding for a finite memoryless channel. Rates use natural logarithms. -/

open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace FeedbackGain.DMC

noncomputable section

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J] [DecidableEq J]

def productMass (p : A → ℝ) (x : J → A) : ℝ :=
  ∏ i, p (x i)

theorem sum_productMass (p : A → ℝ) (hp : ∑ a, p a = 1) :
    ∑ x : J → A, productMass p x = 1 := by
  classical
  rw [show (∑ x : J → A, productMass p x) = ∏ _ : J, ∑ a, p a from
    (Fintype.prod_sum (fun (_ : J) a => p a)).symm]
  simp [hp]

theorem productMass_nonneg (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (x : J → A) :
    0 ≤ productMass p x :=
  Finset.prod_nonneg fun i _ => hp (x i)

private theorem product_expectation (p : A → ℝ) (f : J → A → ℝ) :
    ∑ x : J → A, productMass p x * ∏ j, f j (x j) =
      ∏ j, ∑ a, p a * f j a := by
  classical
  simpa only [productMass, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun (j : J) a => p a * f j a)).symm

theorem coordinate_expectation (p : A → ℝ) (hp : ∑ a, p a = 1)
    (i : J) (f : A → ℝ) :
    ∑ x : J → A, productMass p x * f (x i) = ∑ a, p a * f a := by
  classical
  simpa only [Fintype.prod_ite_eq', mul_ite, mul_one, Finset.sum_ite_irrel, hp] using
    (product_expectation p (fun j a => if j = i then f a else 1))

theorem two_coordinate_product_expectation (p : A → ℝ) (hp : ∑ a, p a = 1)
    (i j : J) (hij : i ≠ j) (f g : A → ℝ) :
    ∑ x : J → A, productMass p x * (f (x i) * g (x j)) =
      (∑ a, p a * f a) * ∑ a, p a * g a := by
  classical
  have h (k : J) :
      (∑ a, p a * ((if k = i then f a else 1) * (if k = j then g a else 1))) =
      (if k = i then ∑ a, p a * f a else 1) *
        (if k = j then ∑ a, p a * g a else 1) := by
    by_cases hi : k = i <;> by_cases hj : k = j
    · exact (hij (hi.symm.trans hj)).elim
    all_goals simp [hi, hj, hij, Ne.symm hij, hp]
  simpa only [Finset.prod_mul_distrib, Fintype.prod_ite_eq', h] using
    (product_expectation p fun k a => (if k = i then f a else 1) *
      (if k = j then g a else 1))

theorem two_coordinate_expectation (p : A → ℝ) (hp : ∑ a, p a = 1)
    (i j : J) (hij : i ≠ j) (f : A → A → ℝ) :
    ∑ x : J → A, productMass p x * f (x i) (x j) =
      ∑ a, ∑ b, p a * p b * f a b := by
  classical
  calc
    _ = ∑ x : J → A, ∑ a : A,
          productMass p x * ((if x i = a then 1 else 0) * f a (x j)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp [ite_mul, eq_comm]
    _ = ∑ a : A, ∑ x : J → A,
          productMass p x * ((if x i = a then 1 else 0) * f a (x j)) :=
        Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [two_coordinate_product_expectation p hp i j hij
        (fun b => if b = a then 1 else 0) (f a)]
      simp [mul_ite, ← Finset.mul_sum, mul_assoc]

variable (p : A → ℝ) (W : A → B → ℝ)

def outputMass (b : B) : ℝ :=
  ∑ a, p a * W a b

def wordKernel (x : J → A) (y : J → B) : ℝ :=
  ∏ j, W (x j) (y j)

theorem sum_wordKernel (hW : ∀ a, ∑ b, W a b = 1) (x : J → A) :
    ∑ y : J → B, wordKernel W x y = 1 := by
  classical
  simpa [wordKernel, hW] using (Fintype.prod_sum (fun (j : J) b => W (x j) b)).symm

theorem wordKernel_nonneg (hW : ∀ a b, 0 ≤ W a b) (x : J → A) (y : J → B) :
    0 ≤ wordKernel W x y :=
  Finset.prod_nonneg fun j _ => hW (x j) (y j)

theorem output_mass_sum (hp : ∑ a, p a = 1) (hW : ∀ a, ∑ b, W a b = 1) :
    ∑ b, outputMass p W b = 1 := by
  unfold outputMass
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hW, hp]

theorem word_output_mass (y : J → B) :
    ∑ x, productMass p x * wordKernel W x y = productMass (outputMass p W) y := by
  classical
  simpa [productMass, wordKernel, outputMass, Finset.prod_mul_distrib] using
    (Fintype.prod_sum fun (j : J) a => p a * W a (y j)).symm

def accepted (τ : ℝ) (x : J → A) (y : J → B) : Prop :=
  τ * productMass (outputMass p W) y ≤ wordKernel W x y

def indicator (P : Prop) : ℝ := if P then 1 else 0

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  unfold indicator
  split <;> norm_num

def missProbability (τ : ℝ) : ℝ :=
  ∑ y : J → B, ∑ x : J → A,
    productMass p x * (wordKernel W x y * indicator (¬ accepted p W τ x y))

def averageError {M : ℕ} (e : Fin M → J → A) (d : (J → B) → Fin M) : ℝ :=
  (∑ m, ∑ y, wordKernel W (e m) y * indicator (d y ≠ m)) / (M : ℝ)

def thresholdDecoder {M : ℕ} (hM : 0 < M) (τ : ℝ) (e : Fin M → J → A)
    (y : J → B) : Fin M :=
  if h : ∃ m, accepted p W τ (e m) y then Classical.choose h else ⟨0, hM⟩

theorem threshold_wrong_le {M : ℕ} (hM : 0 < M) (τ : ℝ)
    (e : Fin M → J → A) (m : Fin M) (y : J → B) :
    indicator (thresholdDecoder p W hM τ e y ≠ m) ≤
      indicator (¬ accepted p W τ (e m) y) +
      ∑ j, indicator (j ≠ m ∧ accepted p W τ (e j) y) := by
  classical
  have hsum : 0 ≤ ∑ j, indicator (j ≠ m ∧ accepted p W τ (e j) y) :=
    Finset.sum_nonneg fun _ _ => indicator_nonneg _
  by_cases herr : thresholdDecoder p W hM τ e y ≠ m
  · by_cases hm : accepted p W τ (e m) y
    · have hwrong : accepted p W τ (e (thresholdDecoder p W hM τ e y)) y := by
        rw [thresholdDecoder, dif_pos ⟨m, hm⟩]
        exact Classical.choose_spec (show ∃ j, accepted p W τ (e j) y from ⟨m, hm⟩)
      have hs := Finset.single_le_sum
        (fun (j : Fin M) (_ : j ∈ Finset.univ) =>
          indicator_nonneg (j ≠ m ∧ accepted p W τ (e j) y))
        (Finset.mem_univ (thresholdDecoder p W hM τ e y))
      simpa [indicator, herr, hwrong, hm] using hs
    · simp only [indicator, if_pos herr, if_pos hm]
      exact le_add_of_nonneg_right hsum
  · simp only [indicator, if_neg herr]
    exact add_nonneg (indicator_nonneg _) hsum

theorem competing_word_probability (hp : ∀ a, 0 ≤ p a)
    (hW : ∀ a b, 0 ≤ W a b) (τ : ℝ) (hτ : 0 < τ)
    (y : J → B) (hy : 0 < productMass (outputMass p W) y) :
    ∑ x : J → A, productMass p x * indicator (accepted p W τ x y) ≤ 1 / τ := by
  classical
  have hsum :
      τ * productMass (outputMass p W) y *
        (∑ x, productMass p x * indicator (accepted p W τ x y)) ≤
      ∑ x, productMass p x * wordKernel W x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : accepted p W τ x y
    · have hx' := hx
      unfold accepted at hx'
      simpa [indicator, hx, mul_comm] using mul_le_mul_of_nonneg_left hx'
        (productMass_nonneg p hp x)
    · simp [indicator, hx, mul_nonneg (productMass_nonneg p hp x)
        (wordKernel_nonneg W hW x y)]
  rw [word_output_mass, mul_comm τ, mul_assoc] at hsum
  apply (le_div_iff₀ hτ).mpr
  linarith only [le_of_mul_le_mul_left (show productMass (outputMass p W) y *
    (τ * (∑ x, productMass p x * indicator (accepted p W τ x y))) ≤
    productMass (outputMass p W) y * 1 by simpa using hsum) hy]

private theorem outputMass_pos (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (b : B) : 0 < outputMass p W b := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 0 < p a := by
    by_contra! h
    have : (∑ a, p a) ≤ 0 := Finset.sum_nonpos fun a _ => h a
    linarith
  exact lt_of_lt_of_le (mul_pos ha (hW a b))
    (Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => mul_nonneg (hp a) (hW a b).le)
      (Finset.mem_univ a))

set_option maxHeartbeats 1000000 in
theorem random_coding_bound (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (hW₁ : ∀ a, ∑ b, W a b = 1)
    {M : ℕ} (hM : 0 < M) (τ : ℝ) (hτ : 0 < τ) :
    ∃ (e : Fin M → J → A) (d : (J → B) → Fin M),
      averageError W e d ≤ missProbability p W (J := J) τ + (M : ℝ) / τ := by
  classical
  let μ : (J → A) → ℝ := productMass p
  have hμ₁ : ∑ x, μ x = 1 := sum_productMass p hp₁
  have hμ (x : J → A) : 0 ≤ μ x := productMass_nonneg p hp x
  let q : (J → B) → ℝ := productMass (outputMass p W)
  have hq (y : J → B) : 0 < q y := Finset.prod_pos fun j _ => outputMass_pos p W hp hp₁ hW (y j)
  have hq₁ : ∑ y, q y = 1 := sum_productMass _ (output_mass_sum p W hp₁ hW₁)
  let P : (Fin M → J → A) → ℝ := productMass μ
  have hP₁ : ∑ e, P e = 1 := sum_productMass μ hμ₁
  have hP (e : Fin M → J → A) : 0 ≤ P e := productMass_nonneg μ hμ e
  let decoder := thresholdDecoder p W hM τ (J := J)
  have hw (e : Fin M → J → A) (m : Fin M) (y : J → B) :
      0 ≤ wordKernel W (e m) y := wordKernel_nonneg W (fun a b => (hW a b).le) _ _
  have hcomp (m j : Fin M) (y : J → B) :
      (∑ e, P e * (wordKernel W (e m) y *
        indicator (j ≠ m ∧ accepted p W τ (e j) y))) ≤ q y / τ := by
    by_cases h : j = m
    · simp [h, indicator, div_nonneg (hq y).le hτ.le]
    · simp only [ne_eq, h, not_false_eq_true, true_and]
      change (∑ e, productMass μ e * (wordKernel W (e m) y *
        indicator (accepted p W τ (e j) y))) ≤ _
      rw [two_coordinate_product_expectation μ hμ₁ m j (Ne.symm h)
        (fun x => wordKernel W x y) (fun x => indicator (accepted p W τ x y))]
      have hquad : ∑ x, μ x * wordKernel W x y = q y := word_output_mass p W y
      rw [hquad, div_eq_mul_inv]
      have hprob := competing_word_probability p W hp (fun a b => (hW a b).le) τ hτ y (hq y)
      exact mul_le_mul_of_nonneg_left (by simpa [μ, one_div] using hprob) (hq y).le
  have hmsg (m : Fin M) (y : J → B) :
      ∑ e, P e * (wordKernel W (e m) y * indicator (decoder e y ≠ m)) ≤
        (∑ x, μ x * (wordKernel W x y * indicator (¬ accepted p W τ x y))) +
          (M : ℝ) * (q y / τ) := by
    calc
      _ ≤ ∑ e, P e * (wordKernel W (e m) y *
          (indicator (¬ accepted p W τ (e m) y) +
           ∑ j, indicator (j ≠ m ∧ accepted p W τ (e j) y))) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (threshold_wrong_le p W hM τ e m y) (hw e m y)) (hP e)
      _ = (∑ x, μ x * (wordKernel W x y * indicator (¬ accepted p W τ x y))) +
          ∑ j : Fin M, ∑ e, P e * (wordKernel W (e m) y *
            indicator (j ≠ m ∧ accepted p W τ (e j) y)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M → J → A)))]
        have H := coordinate_expectation μ hμ₁ m
          (fun x => wordKernel W x y * indicator (¬ accepted p W τ x y))
        change (∑ e, P e * (wordKernel W (e m) y *
          indicator (¬ accepted p W τ (e m) y))) = _ at H
        rw [H]
      _ ≤ _ := by
        apply add_le_add_left
        simpa [nsmul_eq_mul] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcomp m j y
  let err (e : Fin M → J → A) := ∑ m, ∑ y, wordKernel W (e m) y * indicator (decoder e y ≠ m)
  let bd := missProbability p W (J := J) τ + (M : ℝ) / τ
  have havg : ∑ e, P e * err e ≤ (M : ℝ) * bd := by
    have hs (m : Fin M) :
        ∑ y, ∑ e, P e * (wordKernel W (e m) y * indicator (decoder e y ≠ m)) ≤ bd := by
      have H := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hmsg m y
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hq₁] at H
      simpa [bd, missProbability, μ, div_eq_mul_inv] using H
    calc
      _ = ∑ m, ∑ y, ∑ e, P e * (wordKernel W (e m) y * indicator (decoder e y ≠ m)) := by
        simp only [err, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr with m
        rw [Finset.sum_comm]
      _ ≤ _ := by simpa [nsmul_eq_mul] using
        Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hs m
  obtain ⟨e, he⟩ : ∃ e, err e ≤ (M : ℝ) * bd := by
    by_contra! h
    have hpos : ∃ e, 0 < P e := by
      by_contra! hzero
      have : (∑ e, P e) ≤ 0 := Finset.sum_nonpos fun e _ => hzero e
      linarith
    obtain ⟨e, he⟩ := hpos
    have hs := Finset.sum_lt_sum
      (fun e (_ : e ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h e).le (hP e))
      ⟨e, Finset.mem_univ e, mul_lt_mul_of_pos_left (h e) he⟩
    rw [← Finset.sum_mul, hP₁, one_mul] at hs
    exact (not_lt_of_ge havg) hs
  refine ⟨e, decoder e, (div_le_iff₀ (by exact_mod_cast hM)).mpr ?_⟩
  simpa [averageError, err, bd, mul_comm] using he

def expected (ρ : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, ρ a * f a

def variance (ρ : A → ℝ) (f : A → ℝ) : ℝ :=
  expected ρ fun a => (f a - expected ρ f)^2

theorem variance_nonneg (ρ : A → ℝ) (hρ : ∀ a, 0 ≤ ρ a) (f : A → ℝ) :
    0 ≤ variance ρ f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hρ a) (sq_nonneg _)

theorem product_variance (ρ : A → ℝ) (hρ₁ : ∑ a, ρ a = 1)
    (f : A → ℝ) (n : ℕ) :
    ∑ x : Fin n → A, productMass ρ x *
      ((∑ i, f (x i)) - (n : ℝ) * expected ρ f)^2 = (n : ℝ) * variance ρ f := by
  classical
  let c : A → ℝ := fun a => f a - expected ρ f
  have hc : ∑ a, ρ a * c a = 0 := by
    simp only [c, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hρ₁, one_mul]
    exact sub_self (expected ρ f)
  have hcross (i j : Fin n) :
      ∑ x : Fin n → A, productMass ρ x * (c (x i) * c (x j)) =
        if j = i then variance ρ f else 0 := by
    by_cases hji : j = i
    · subst j
      simpa [variance, expected, pow_two, c] using
        coordinate_expectation ρ hρ₁ i (fun a => c a * c a)
    · simp [hji, two_coordinate_product_expectation ρ hρ₁ i j (Ne.symm hji), hc]
  have hcenter (x : Fin n → A) :
      (∑ i, f (x i)) - (n : ℝ) * expected ρ f = ∑ i, c (x i) := by
    simp [c, Finset.sum_sub_distrib, nsmul_eq_mul]
  calc
    _ = ∑ x : Fin n → A, ∑ i, ∑ j, productMass ρ x * (c (x i) * c (x j)) := by
      simp only [hcenter, pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j, ∑ x : Fin n → A, productMass ρ x * (c (x i) * c (x j)) := by
      rw [Finset.sum_comm]
      congr with i
      rw [Finset.sum_comm]
    _ = _ := by simp [hcross, nsmul_eq_mul]

theorem lower_tail (ρ : A → ℝ) (hρ : ∀ a, 0 ≤ ρ a) (hρ₁ : ∑ a, ρ a = 1)
    (f : A → ℝ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∑ x : Fin n → A, productMass ρ x *
        indicator ((∑ i, f (x i)) < (n : ℝ) * (expected ρ f - δ)) ≤
      variance ρ f / ((n : ℝ) * δ^2) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : 0 < (n : ℝ) * δ := mul_pos hnR hδ
  calc
    _ ≤ ∑ x : Fin n → A, productMass ρ x *
        (((∑ i, f (x i)) - (n : ℝ) * expected ρ f)^2 / ((n : ℝ) * δ)^2) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (productMass_nonneg ρ hρ x)
      by_cases hx : (∑ i, f (x i)) < (n : ℝ) * (expected ρ f - δ)
      · simp only [indicator, if_pos hx]
        apply (le_div_iff₀ (sq_pos_of_pos hscale)).mpr
        rw [one_mul, ← sq_abs ((∑ i, f (x i)) - (n : ℝ) * expected ρ f)]
        apply pow_le_pow_left₀ hscale.le
        have H : (n : ℝ) * δ ≤ -((∑ i, f (x i)) - (n : ℝ) * expected ρ f) := by
          rw [mul_sub] at hx
          linarith
        exact H.trans (neg_le_abs _)
      · simp only [indicator, if_neg hx]
        exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      simp only [← mul_div_assoc, ← Finset.sum_div, product_variance ρ hρ₁ f n]
      field_simp

def jointMass (z : A × B) : ℝ :=
  p z.1 * W z.1 z.2

def informationValue (z : A × B) : ℝ :=
  Real.log (W z.1 z.2 / outputMass p W z.2)

def information : ℝ :=
  expected (jointMass p W) (informationValue p W)

theorem jointMass_sum (hp₁ : ∑ a, p a = 1) (hW₁ : ∀ a, ∑ b, W a b = 1) :
    ∑ z : A × B, jointMass p W z = 1 := by
  rw [Fintype.sum_prod_type]
  simp [jointMass, ← Finset.mul_sum, hW₁, hp₁]

theorem log_word_ratio (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (x : J → A) (y : J → B) :
    Real.log (wordKernel W x y / productMass (outputMass p W) y) =
      ∑ j, informationValue p W (x j, y j) := by
  unfold wordKernel productMass informationValue
  rw [← Finset.prod_div_distrib]
  exact Real.log_prod _ _ (fun j _ => (div_pos (hW _ _) (outputMass_pos p W hp hp₁ hW _)).ne')

theorem missProbability_bound (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (hW₁ : ∀ a, ∑ b, W a b = 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    missProbability p W (J := Fin n) (Real.exp ((n : ℝ) * (information p W - δ))) ≤
      variance (jointMass p W) (informationValue p W) / ((n : ℝ) * δ^2) := by
  classical
  let e : ((Fin n → B) × (Fin n → A)) ≃ (Fin n → A × B) :=
    { toFun := fun yx j => (yx.2 j, yx.1 j)
      invFun := fun z => (fun j => (z j).2, fun j => (z j).1)
      left_inv := by intro yx; cases yx; rfl
      right_inv := by intro z; rfl }
  have hq (y : Fin n → B) : 0 < productMass (outputMass p W) y :=
    Finset.prod_pos fun j _ => outputMass_pos p W hp hp₁ hW (y j)
  have hw (x : Fin n → A) (y : Fin n → B) : 0 < wordKernel W x y :=
    Finset.prod_pos fun j _ => hW (x j) (y j)
  have ht (x : Fin n → A) (y : Fin n → B) :
      (¬ accepted p W (Real.exp ((n : ℝ) * (information p W - δ))) x y) ↔
      (∑ j, informationValue p W (x j, y j)) <
        (n : ℝ) * (information p W - δ) := by
    rw [← log_word_ratio p W hp hp₁ hW, ← not_le]
    unfold accepted
    rw [Real.le_log_iff_exp_le (div_pos (hw x y) (hq y)), le_div_iff₀ (hq y)]
  calc
    _ = ∑ z : Fin n → A × B, productMass (jointMass p W) z *
        indicator ((∑ j, informationValue p W (z j)) < (n : ℝ) * (information p W - δ)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [e, Equiv.coe_fn_mk, productMass, jointMass, wordKernel,
        Finset.prod_mul_distrib, ht]
      ring
    _ ≤ _ := lower_tail (jointMass p W) (fun z => mul_nonneg (hp z.1) (hW z.1 z.2).le)
      (jointMass_sum p W hp₁ hW₁) (informationValue p W) hn hδ

/-- A positive channel attains every nonnegative rate strictly below the
mutual information of a fixed input law. The proof gives arbitrarily small
average error at every sufficiently large block length. -/
theorem strict_rate_achievable (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (hW₁ : ∀ a, ∑ b, W a b = 1)
    {R : ℝ} (hR₀ : 0 ≤ R) (hR : R < information p W) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (e : Fin M → Fin n → A) (d : (Fin n → B) → Fin M),
      0 < M ∧ R ≤ Real.log (M : ℝ) / (n : ℝ) ∧ averageError W e d ≤ ε := by
  let δ := (information p W - R)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let V := variance (jointMass p W) (informationValue p W)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((V / δ^2 + 2/δ)/ε))
  refine ⟨N, fun n hn => ?_⟩
  have hnR : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _)
    (hN.trans_le (by exact_mod_cast hn))
  have hn₀ : 0 < n := by exact_mod_cast hnR
  have hn_large : (V / δ^2 + 2/δ)/ε < (n : ℝ) :=
    (le_max_right _ _).trans_lt (hN.trans_le (by exact_mod_cast hn))
  have hRδ : information p W - δ = R + δ := by dsimp [δ]; ring
  let x := Real.exp ((n : ℝ) * R)
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : 1 ≤ x := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hnR.le hR₀)
  let M := ⌈x⌉₊
  have hMx : x ≤ (M : ℝ) := Nat.le_ceil _
  have hMR : 0 < (M : ℝ) := hx.trans_le hMx
  have hM : 0 < M := by exact_mod_cast hMR
  let τ := Real.exp ((n : ℝ) * (information p W - δ))
  have hτ : 0 < τ := Real.exp_pos _
  obtain ⟨e,d,herr⟩ := random_coding_bound p W hp hp₁ hW hW₁ (J := Fin n) hM τ hτ
  refine ⟨M,e,d,hM,?_,?_⟩
  · apply (le_div_iff₀ hnR).mpr
    rw [Real.le_log_iff_exp_le hMR, mul_comm]
    exact hMx
  · have hmiss := missProbability_bound p W hp hp₁ hW hW₁ hn₀ hδ
    have hM₂ : (M : ℝ) ≤ 2*x := by
      have hceil := Nat.ceil_lt_add_one hx.le
      change (M : ℝ) < x + 1 at hceil
      linarith
    have hτx : τ = x * Real.exp ((n : ℝ) * δ) := by
      rw [show τ = Real.exp ((n : ℝ) * (information p W - δ)) from rfl,
        hRδ, mul_add, Real.exp_add]
    have hMτ : (M : ℝ) / τ ≤ 2 / ((n : ℝ) * δ) := by
      calc
        _ ≤ (2*x)/τ := div_le_div_of_nonneg_right hM₂ hτ.le
        _ = 2 / Real.exp ((n : ℝ) * δ) := by
          rw [hτx]
          field_simp
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hnR hδ)
          linarith [Real.add_one_le_exp ((n : ℝ) * δ)]
    have hsum :
        V / ((n : ℝ) * δ^2) + 2 / ((n : ℝ) * δ) ≤ ε := by
      have hlast : (V / δ^2 + 2/δ)/(n : ℝ) ≤ ε := by
        apply (div_le_iff₀ hnR).mpr
        linarith only [(div_lt_iff₀ hε).mp hn_large]
      convert hlast using 1
      field_simp
    exact herr.trans ((add_le_add hmiss hMτ).trans hsum)

def divergence (u q : B → ℝ) : ℝ :=
  ∑ b, u b * Real.log (u b / q b)

theorem divergence_wordKernel (q : B → ℝ) (hq : ∀ b, 0 < q b)
    (hW : ∀ a b, 0 < W a b) (hW₁ : ∀ a, ∑ b, W a b = 1) (x : J → A) :
    divergence (wordKernel W x) (productMass q) = ∑ i, divergence (W (x i)) q := by
  classical
  have hlog (y : J → B) :
      Real.log (wordKernel W x y / productMass q y) =
        ∑ j, Real.log (W (x j) (y j) / q (y j)) := by
    simp only [wordKernel, productMass, ← Finset.prod_div_distrib]
    exact Real.log_prod _ _ (fun j _ => (div_pos (hW _ _) (hq _)).ne')
  have hj (j : J) (f : B → ℝ) :
      ∑ y : J → B, wordKernel W x y * f (y j) = ∑ b, W (x j) b * f b := by
    calc
      _ = ∑ y : J → B, ∏ i, W (x i) (y i) * (if i = j then f (y i) else 1) := by
        simp only [wordKernel, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
      _ = ∏ i : J, ∑ b, W (x i) b * (if i = j then f b else 1) :=
        (Fintype.prod_sum (fun (i : J) b => W (x i) b * (if i = j then f b else 1))).symm
      _ = _ := by simp only [mul_ite, mul_one, Finset.sum_ite_irrel, hW₁,
        Fintype.prod_ite_eq']
  simp only [divergence, hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => hj j (fun b => Real.log (W (x j) b / q b))

theorem information_eq_mean_divergence (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (q : B → ℝ) (hq : ∀ b, 0 < q b) :
    information p W =
      (∑ a, p a * divergence (W a) q) - divergence (outputMass p W) q := by
  classical
  have hlog (a : A) (b : B) :
      Real.log (W a b / outputMass p W b) =
        Real.log (W a b / q b) - Real.log (outputMass p W b / q b) := by
    have hqo := outputMass_pos p W hp hp₁ hW b
    rw [Real.log_div (hW a b).ne' hqo.ne', Real.log_div (hW a b).ne' (hq b).ne',
      Real.log_div hqo.ne' (hq b).ne']
    ring
  unfold information expected jointMass informationValue divergence
  rw [Fintype.sum_prod_type]
  simp only [hlog, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  simp [outputMass, ← Finset.sum_mul, ← mul_assoc]

theorem divergence_le_chi_sq (u q : B → ℝ) (hu : ∀ b, 0 < u b) (hq : ∀ b, 0 < q b)
    (hu₁ : ∑ b, u b = 1) (hq₁ : ∑ b, q b = 1) :
    divergence u q ≤ ∑ b, (u b - q b)^2 / q b := by
  calc
    _ ≤ ∑ b, ((u b - q b)^2 / q b + (u b - q b)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        _ ≤ u b * (u b / q b - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hu b) (hq b))) (hu b).le
        _ = _ := by field_simp [(hq b).ne']; ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hu₁, hq₁]

def extendedKernel (L : B → ℝ) (a : Option A) : B → ℝ :=
  a.elim L W

def rarePrior (θ : ℝ) (a : Option A) : ℝ :=
  a.elim θ (fun a => (1-θ) * p a)

theorem rarePrior_nonneg (hp : ∀ a, 0 ≤ p a) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (a : Option A) : 0 ≤ rarePrior p θ a := by
  cases a with
  | none => exact hθ₀
  | some a => exact mul_nonneg (sub_nonneg.mpr hθ₁) (hp a)

theorem rarePrior_sum (hp₁ : ∑ a, p a = 1) (θ : ℝ) :
    ∑ a, rarePrior p θ a = 1 := by
  simp [Fintype.sum_option, rarePrior, ← Finset.mul_sum, hp₁]

/-- Adding a new row with larger divergence than the mean baseline divergence
strictly increases mutual information, when the old input prior induces the
reference output law. -/
theorem information_rare_mixture_gt (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hW : ∀ a b, 0 < W a b) (hW₁ : ∀ a, ∑ b, W a b = 1)
    (L : B → ℝ) (hL : ∀ b, 0 < L b) (hL₁ : ∑ b, L b = 1)
    (q : B → ℝ) (hq : ∀ b, 0 < q b) (havg : outputMass p W = q)
    (C : ℝ) (hC : (∑ a, p a * divergence (W a) q) = C)
    (hgain : C < divergence L q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ C < information (rarePrior p θ) (extendedKernel W L) := by
  let D := divergence L q - C
  let χ := ∑ b, (L b - q b)^2 / q b
  have hD : 0 < D := sub_pos.mpr hgain
  have hχ : 0 ≤ χ :=
    Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hq b).le
  let θ := min (1/2 : ℝ) (D / (2*(χ+1)))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hD (by positivity))
  have hθ₁ : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hfactor : θ * χ < D := by
    have h := (le_div_iff₀ (show 0 < 2*(χ+1) by positivity)).mp
      (min_le_right (1/2 : ℝ) (D / (2*(χ+1))))
    nlinarith [mul_nonneg hθ.le hχ]
  refine ⟨θ,hθ,hθ₁,?_⟩
  let u := outputMass (rarePrior p θ) (extendedKernel W L)
  have hu (b : B) : u b = (1-θ) * q b + θ * L b := by
    simp [u, outputMass, Fintype.sum_option, rarePrior, extendedKernel, mul_assoc,
      ← Finset.mul_sum, show (∑ a, p a * W a b) = q b from congrFun havg b, add_comm]
  have hp' := rarePrior_nonneg p hp hθ.le hθ₁.le
  have hp₁' := rarePrior_sum p hp₁ θ
  have hW' (a : Option A) (b : B) : 0 < extendedKernel W L a b := by
    cases a <;> first | exact hL b | exact hW _ b
  have hW₁' (a : Option A) : ∑ b, extendedKernel W L a b = 1 := by
    cases a <;> first | exact hL₁ | exact hW₁ _
  have H := information_eq_mean_divergence _ _ hp' hp₁' hW' q hq
  have hχ' : divergence u q ≤ θ^2*χ := by
    have h := divergence_le_chi_sq u q (outputMass_pos _ _ hp' hp₁' hW') hq
      (output_mass_sum _ _ hp₁' hW₁') (havg ▸ output_mass_sum p W hp₁ hW₁)
    apply h.trans
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => ?_).le
    rw [hu]
    ring
  have hmean :
      (∑ a, rarePrior p θ a * divergence (extendedKernel W L a) q) =
        θ * divergence L q + (1-θ) * C := by
    simp [Fintype.sum_option, rarePrior, extendedKernel, mul_assoc, ← Finset.mul_sum, hC]
  rw [H, hmean]
  change C < θ * divergence L q + (1-θ)*C - divergence u q
  nlinarith [mul_lt_mul_of_pos_left hfactor hθ]

end

end FeedbackGain.DMC
