import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite relative entropy in nats. The reference weights are positive, and
the numerator weights may vanish. -/

open scoped BigOperators

namespace FeedbackGain.Operational

noncomputable def finiteKL {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  ∑ y, p y * Real.log (p y / q y)

theorem mul_log_div_eq_sub {p q : ℝ} (hq : 0 < q) :
    p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
  by_cases hp : p = 0
  · simp [hp]
  rw [Real.log_div hp hq.ne', mul_sub]

theorem finiteKL_chain {Y Z : Type*} [Fintype Y] [Fintype Z]
    (r q : Y → ℝ) (p k : Y → Z → ℝ)
    (hq : ∀ y, 0 < q y) (hk : ∀ y z, 0 < k y z) (hp_sum : ∀ y, ∑ z, p y z = 1) :
    finiteKL (fun yz : Y × Z => r yz.1 * p yz.1 yz.2)
        (fun yz => q yz.1 * k yz.1 yz.2) =
      finiteKL r q + ∑ y, r y * finiteKL (p y) (k y) := by
  have hpoint (y : Y) (z : Z) :
      r y * p y z * Real.log (r y * p y z / (q y * k y z)) =
        (r y * Real.log (r y / q y)) * p y z +
          r y * (p y z * Real.log (p y z / k y z)) := by
    by_cases hry : r y = 0
    · simp [hry]
    by_cases hpyz : p y z = 0
    · simp [hpyz]
    rw [← div_mul_div_comm, Real.log_mul (div_ne_zero hry (hq y).ne')
      (div_ne_zero hpyz (hk y z).ne')]
    ring
  unfold finiteKL
  rw [Fintype.sum_prod_type]
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]

theorem mul_log_div_mix_le {I : Type*} [Fintype I] (w v : I → ℝ) (q : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hv : ∀ i, 0 ≤ v i) (hq : 0 < q) :
    (∑ i, w i * v i) * Real.log ((∑ i, w i * v i) / q) ≤
      ∑ i, w i * (v i * Real.log (v i / q)) := by
  have hJ : (∑ i, w i * v i) * Real.log (∑ i, w i * v i) ≤
      ∑ i, w i * (v i * Real.log (v i)) := by
    simpa only [smul_eq_mul] using
      Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w) (p := v)
        (fun i _ => hw i) hw_sum (fun i _ => hv i)
  rw [mul_log_div_eq_sub hq]
  calc
    _ ≤ (∑ i, w i * (v i * Real.log (v i))) - (∑ i, w i * v i) * Real.log q :=
      sub_le_sub_right hJ _
    _ = _ := by
      simp only [mul_log_div_eq_sub hq, mul_sub, Finset.sum_sub_distrib,
        ← mul_assoc, ← Finset.sum_mul]

/-- Convexity under a finite mixture of output laws. -/
theorem finiteKL_mix_le {I Y : Type*} [Fintype I] [Fintype Y]
    (w : I → ℝ) (p : I → Y → ℝ) (q : Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hp : ∀ i y, 0 ≤ p i y) (hq : ∀ y, 0 < q y) :
    finiteKL (fun y => ∑ i, w i * p i y) q ≤ ∑ i, w i * finiteKL (p i) q := by
  unfold finiteKL
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ =>
    mul_log_div_mix_le w (fun i => p i y) (q y) hw hw_sum (fun i => hp i y) (hq y)

theorem finiteKL_equiv {Y Z : Type*} [Fintype Y] [Fintype Z]
    (e : Y ≃ Z) (p q : Z → ℝ) :
    finiteKL (p ∘ e) (q ∘ e) = finiteKL p q :=
  Fintype.sum_equiv e _ _ fun _ => rfl

theorem finiteKL_nonneg {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq : ∀ y, 0 < q y) (hq_sum : ∑ y, q y = 1) :
    0 ≤ finiteKL p q := by
  have hratio (y : Y) : q y * (p y / q y) = p y := by
    rw [mul_comm, div_mul_cancel₀ _ (hq y).ne']
  have hJ := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := q)
    (p := fun y => p y / q y) (fun y _ => (hq y).le) hq_sum
      (fun y _ => (div_nonneg (hp y) (hq y).le : 0 ≤ p y / q y))
  simpa only [smul_eq_mul, ← mul_assoc, hratio, hp_sum, Real.log_one, mul_zero,
    finiteKL] using hJ

/-- Comparing all output laws to a common reference separates the mean
divergence into mutual information and the divergence of the mixture. -/
theorem finiteKL_golden {I Y : Type*} [Fintype I] [Fintype Y]
    (w : I → ℝ) (p : I → Y → ℝ) (q pbar : Y → ℝ)
    (hq : ∀ y, 0 < q y) (hbar : ∀ y, 0 < pbar y)
    (hmix : ∀ y, ∑ i, w i * p i y = pbar y) :
    (∑ i, w i * finiteKL (p i) q) =
      (∑ i, w i * finiteKL (p i) pbar) + finiteKL pbar q := by
  have hpoint (i : I) (y : Y) :
      p i y * Real.log (p i y / q y) =
        p i y * Real.log (p i y / pbar y) +
        p i y * Real.log (pbar y / q y) := by
    rw [mul_log_div_eq_sub (hq y), mul_log_div_eq_sub (hbar y),
      Real.log_div (hbar y).ne' (hq y).ne']
    ring
  unfold finiteKL
  simp only [Finset.mul_sum]
  simp_rw [hpoint, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hmix]

theorem finiteKL_le_log_card {Y : Type*} [Fintype Y] [Nonempty Y]
    (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1) :
    finiteKL p (fun _ => 1 / (Fintype.card Y : ℝ)) ≤ Real.log (Fintype.card Y) := by
  have hcard : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < 1 / (Fintype.card Y : ℝ) := one_div_pos.mpr hcard
  have hp_le (y : Y) : p y ≤ 1 := by
    classical
    rw [← hp_sum]
    exact Finset.single_le_sum (fun z _ => hp z) (Finset.mem_univ y)
  unfold finiteKL
  simp_rw [mul_log_div_eq_sub hq, one_div, Real.log_inv, mul_neg, sub_neg_eq_add]
  calc
    _ ≤ ∑ y, p y * Real.log (Fintype.card Y) :=
      Finset.sum_le_sum fun y _ => add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (hp y) (Real.log_nonpos (hp y) (hp_le y)))
    _ = _ := by rw [← Finset.sum_mul, hp_sum, one_mul]

theorem mul_log_div_le_chi_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * Real.log (p / q) ≤ (p - q)^2 / q + (p - q) := by
  have h : p * Real.log (p / q) ≤ p * (p / q - 1) := by
    rcases hp.eq_or_lt with rfl | hp
    · simp
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  convert h using 1
  field_simp
  ring

theorem finiteKL_le_chiSquare {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y) (hsum : ∑ y, p y = ∑ y, q y) :
    finiteKL p q ≤ ∑ y, (p y - q y)^2 / q y := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_log_div_le_chi_add (hp y) (hq y)
  simpa only [finiteKL, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hsum, sub_self, add_zero] using h

theorem finiteKL_perturb_le {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y) (hsum : ∑ y, p y = ∑ y, q y)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    finiteKL (fun y => (1 - δ) * q y + δ * p y) q ≤
      δ^2 * ∑ y, (p y - q y)^2 / q y := by
  have h := finiteKL_le_chiSquare (fun y => (1 - δ) * q y + δ * p y) q
    (fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁) (hq y).le)
      (mul_nonneg hδ₀ (hp y))) hq (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
        ring)
  rw [Finset.mul_sum]
  refine h.trans_eq (Finset.sum_congr rfl ?_)
  intro y _
  ring

/-- A row with excess divergence raises mutual information when introduced
with small probability into an ensemble with output distribution q. -/
theorem exists_perturb_gain {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y) (hsum : ∑ y, p y = ∑ y, q y)
    {C : ℝ} (hC : C < finiteKL p q) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      C < (1 - δ) * C + δ * finiteKL p q -
        finiteKL (fun y => (1 - δ) * q y + δ * p y) q := by
  let gain := finiteKL p q - C
  let loss := ∑ y, (p y - q y)^2 / q y
  have hgain : 0 < gain := sub_pos.mpr hC
  have hloss : 0 ≤ loss := Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hq y).le
  let δ := min (1 / 2) (gain / (2 * (loss + 1)))
  have hδ₀ : 0 < δ := lt_min (by norm_num) (div_pos hgain (by positivity))
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ₀, hδ₁, ?_⟩
  have hg : δ * loss < gain := calc
    δ * loss ≤ δ * (loss + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₀.le
    _ ≤ (gain / (2 * (loss + 1))) * (loss + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = gain / 2 := by
      have hplus : loss + 1 ≠ 0 := by positivity
      field_simp
    _ < gain := by linarith
  have hlin := mul_lt_mul_of_pos_left hg hδ₀
  have hquad := finiteKL_perturb_le p q hp hq hsum hδ₀.le hδ₁.le
  change _ ≤ δ^2 * loss at hquad
  dsimp [gain] at hlin
  linarith

end FeedbackGain.Operational
