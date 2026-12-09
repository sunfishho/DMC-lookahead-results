import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite-code converse bound

Tilting the reference law to put half its mass on correctly decoded pairs
gives a bound on success probability in terms of mean output divergence.
All logarithms in this file are natural.
-/

open scoped BigOperators

namespace FeedbackGain.Operational

theorem sub_le_mul_log_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hmul := mul_le_mul_of_nonneg_left h hp.le
  simp only [Real.log_div hq.ne' hp.ne', mul_sub, mul_one] at hmul
  have hcancel : p * (q / p) = q := by field_simp
  rw [hcancel] at hmul
  rw [Real.log_div hp.ne' hq.ne']
  linarith

/-- A Fano-type bound with an explicit, arbitrary reference output law. -/
theorem decoder_success_log_le_div {M Y : Type*}
    [Fintype M] [Fintype Y] [Nonempty M] [DecidableEq M]
    (p : M → Y → ℝ) (q : Y → ℝ) (decode : Y → M)
    (hp : ∀ m y, 0 ≤ p m y) (hp_sum : ∀ m, ∑ y, p m y = 1)
    (hq : ∀ y, 0 < q y) (hq_sum : ∑ y, q y = 1) :
    ((∑ y, p (decode y) y) / (Fintype.card M : ℝ)) *
        Real.log (Fintype.card M : ℝ) - Real.log 2 ≤
      (∑ m, ∑ y, p m y * Real.log (p m y / q y)) / (Fintype.card M : ℝ) := by
  let N : ℝ := Fintype.card M
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let tilt (m : M) (y : Y) : ℝ := q y * (1 + if m = decode y then N else 0) / 2
  have htilt (m : M) (y : Y) : 0 < tilt m y := by
    have hfactor : 0 < 1 + (if m = decode y then N else 0) := by
      split <;> positivity
    exact div_pos (mul_pos (hq y) hfactor) (by norm_num)
  have htilt_sum_y (y : Y) : ∑ m, tilt m y = q y * N := by
    have heq : (fun m => tilt m y) =
        fun m => q y / 2 + if m = decode y then q y * N / 2 else 0 := by
      funext m
      by_cases hm : m = decode y <;> simp [tilt, hm, mul_add, add_div]
    rw [heq, Finset.sum_add_distrib]
    simp [N]
    ring
  have htilt_sum : ∑ m, ∑ y, tilt m y = N := by
    rw [Finset.sum_comm]
    simp only [htilt_sum_y, ← Finset.sum_mul, hq_sum, one_mul]
  have hp_total : ∑ m, ∑ y, p m y = N := by simp [hp_sum, N]
  have hcorrect :
      ∑ m, ∑ y, (if m = decode y then p m y * Real.log (N + 1) else 0) =
        (∑ y, p (decode y) y) * Real.log (N + 1) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    simp
  have hpoint (m : M) (y : Y) :
      p m y * Real.log (p m y / tilt m y) =
        p m y * Real.log (p m y / q y)
          - (if m = decode y then p m y * Real.log (N + 1) else 0)
          + p m y * Real.log 2 := by
    by_cases hpm : p m y = 0
    · simp [hpm]
    rw [Real.log_div hpm (htilt m y).ne', Real.log_div hpm (hq y).ne']
    unfold tilt
    by_cases heq : m = decode y
    · simp only [heq, if_true]
      have h1N : 1 + N ≠ 0 := by positivity
      rw [Real.log_div (mul_ne_zero (hq y).ne' h1N) (by norm_num),
        Real.log_mul (hq y).ne' h1N, add_comm 1 N]
      ring
    · simp only [heq, if_false, add_zero, mul_one, sub_zero]
      rw [Real.log_div (hq y).ne' (by norm_num)]
      ring
  have hgibbs : 0 ≤ ∑ m, ∑ y, p m y * Real.log (p m y / tilt m y) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun m _ =>
      Finset.sum_le_sum (s := Finset.univ) fun y _ =>
        sub_le_mul_log_div (hp m y) (htilt m y)
    simpa only [Finset.sum_sub_distrib, hp_total, htilt_sum, sub_self] using h
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcorrect,
    ← Finset.sum_mul, hp_total] at hgibbs
  have hS : 0 ≤ ∑ y, p (decode y) y := Finset.sum_nonneg fun y _ => hp _ _
  have hlog : Real.log N ≤ Real.log (N + 1) := Real.log_le_log hN (by linarith)
  have hm := mul_le_mul_of_nonneg_left hlog hS
  change (∑ y, p (decode y) y) / N * Real.log N - Real.log 2 ≤ _ / N
  rw [le_div_iff₀ hN]
  calc
    _ = (∑ y, p (decode y) y) * Real.log N - N * Real.log 2 := by field_simp
    _ ≤ (∑ y, p (decode y) y) * Real.log (N + 1) - N * Real.log 2 := by linarith
    _ ≤ _ := by linarith

/-- The large-block consequence of a finite-code converse inequality. The
coding hypothesis allows different codes at each sufficiently large block
length. -/
theorem rate_le_of_decoder_bound {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 0 < m ∧ r * n ≤ Real.log m ∧
        ∃ err : ℝ, err ≤ δ ∧
          (1 - err) * Real.log m ≤ (n : ℝ) * C + Real.log 2) :
    r ≤ C := by
  by_contra! hCr
  let δ : ℝ := min (1 / 2) ((r - C) / (2 * (r + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hCr) (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδr : δ * r < r - C := calc
    δ * r ≤ δ * (r + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    _ ≤ ((r - C) / (2 * (r + 1))) * (r + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = (r - C) / 2 := by
      have hplus : r + 1 ≠ 0 := by positivity
      field_simp
    _ < r - C := by linarith
  let gap : ℝ := (1 - δ) * r - C
  have hgap : 0 < gap := by dsimp [gap]; linarith
  obtain ⟨N, hN⟩ := h δ hδ0
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log 2 / gap)
  let n := max N k
  have hn : Real.log 2 / gap < (n : ℝ) :=
    hk.trans_le (by exact_mod_cast le_max_right N k)
  obtain ⟨m, hm, hrate, err, herr, hbound⟩ := hN n (le_max_left N k)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left hrate (sub_nonneg.mpr hδ1)
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left herr 1) hlog
  have h₃ := h₁.trans (h₂.trans hbound)
  have h₄ := (div_lt_iff₀ hgap).mp hn
  dsimp [gap] at h₄
  linarith

end FeedbackGain.Operational
