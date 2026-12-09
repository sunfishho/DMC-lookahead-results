import MatrixWords
import Mathlib.Data.Real.Basic

/-! The potential contribution from possible future matrix products. -/

namespace FeedbackGain

open scoped Matrix

variable {B : Matrices} {p : Belief}

theorem belief_le_one (hp : IsBelief p) (t : State) : p t ≤ 1 := by
  rw [← hp.mass]
  exact Finset.single_le_sum (f := p) (fun s _ => hp.nonneg s) (Finset.mem_univ t)

theorem belief_sub_uniform_abs_le (hp : IsBelief p) (t : State) :
    |(p - uniformState) t| ≤ 1 := by
  rw [Pi.sub_apply, abs_le]
  change -1 ≤ p t - (1/21 : ℚ) ∧ p t - (1/21 : ℚ) ≤ 1
  constructor <;> linarith [hp.nonneg t, belief_le_one hp t]

theorem mulVec_small (hB : MatrixConditions B) (i : Fin 2) (x : Belief)
    (hx : ∀ t, |x t| ≤ 1) (s : State) :
    |(B i *ᵥ x) s| ≤ 21 * eps^4 := by
  rw [Matrix.mulVec, dotProduct]
  calc
    |∑ t, B i s t * x t| ≤ ∑ t, |B i s t * x t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : State, eps^4 := by
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul]
      calc
        |B i s t| * |x t| ≤ |B i s t| * 1 :=
          mul_le_mul_of_nonneg_left (hx t) (abs_nonneg _)
        _ ≤ eps^4 := by simpa using hB.small i s t
    _ = 21 * eps^4 := by simp

theorem applyWord_small (hB : MatrixConditions B) (w : Word) (hw : w ≠ [])
    (x : Belief) (hx : ∀ t, |x t| ≤ 1) (s : State) :
    |applyWord B w x s| ≤ 21 * eps^4 := by
  induction w generalizing x with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    rw [applyWord_cons]
    by_cases he : w = []
    · subst w
      exact mulVec_small hB i x hx s
    · exact ih he _ (fun t => le_trans (mulVec_small hB i x hx t) (by norm_num [eps]))

noncomputable def wordRisk (B : Matrices) (p : Belief) (w : Word) : ℝ :=
  max 0 (-((applyWord B w (p - uniformState) 9 : ℚ) : ℝ))

noncomputable def matrixRisk (B : Matrices) (p : Belief) : ℝ :=
  sSup (Set.range (wordRisk B p))

theorem wordRisk_nonneg (B : Matrices) (p : Belief) (w : Word) :
    0 ≤ wordRisk B p w := le_max_left _ _

theorem wordRisk_le (hB : MatrixConditions B) (hp : IsBelief p) (w : Word) :
    wordRisk B p w ≤ 1/21 := by
  have hq : -(applyWord B w (p - uniformState) 9) ≤ 1/21 := by
    by_cases hw : w = []
    · subst w
      change -(p 9 - 1/21) ≤ 1/21
      linarith [hp.nonneg 9]
    · exact le_trans (neg_le_abs _) (le_trans
        (applyWord_small hB w hw _ (belief_sub_uniform_abs_le hp) 9) (by norm_num [eps]))
  apply max_le (by norm_num)
  rw [← Rat.cast_neg, ← show ((1/21 : ℚ) : ℝ) = 1/21 by norm_num]
  exact Rat.cast_le.mpr hq

theorem matrixRisk_bddAbove (hB : MatrixConditions B) (hp : IsBelief p) :
    BddAbove (Set.range (wordRisk B p)) :=
  ⟨1/21, fun _ ⟨w, hw⟩ => hw ▸ wordRisk_le hB hp w⟩

theorem wordRisk_le_matrixRisk (hB : MatrixConditions B) (hp : IsBelief p) (w : Word) :
    wordRisk B p w ≤ matrixRisk B p :=
  le_csSup (matrixRisk_bddAbove hB hp) ⟨w, rfl⟩

theorem matrixRisk_nonneg (hB : MatrixConditions B) (hp : IsBelief p) :
    0 ≤ matrixRisk B p :=
  le_trans (wordRisk_nonneg B p []) (wordRisk_le_matrixRisk hB hp [])

theorem matrixRisk_le (hB : MatrixConditions B) (hp : IsBelief p) :
    matrixRisk B p ≤ 1/21 := by
  unfold matrixRisk
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  exact wordRisk_le hB hp w

theorem matrixRisk_uniform (hB : MatrixConditions B) : matrixRisk B uniformState = 0 := by
  have hz (w : Word) : applyWord B w (0 : Belief) = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih => simp [ih]
  apply le_antisymm _ (matrixRisk_nonneg hB uniform_isBelief)
  unfold matrixRisk
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  simp [wordRisk, hz]

theorem matrixRisk_readout_le (hB : MatrixConditions B) (hp : IsBelief p) :
    (1/21 : ℝ) - (p 9 : ℝ) ≤ matrixRisk B p := by
  have he := le_max_right (0 : ℝ) (-((p 9 - 1/21 : ℚ) : ℝ))
  have ht := wordRisk_le_matrixRisk hB hp []
  have hadd : (1/21 : ℝ) - (p 9 : ℝ) = -((p 9 - 1/21 : ℚ) : ℝ) := by push_cast; ring
  rw [hadd]
  exact le_trans he ht

theorem matrixRisk_honest_step (hB : MatrixConditions B) (hp : IsBelief p) (i : Fin 2) :
    matrixRisk B (posterior B p honest (matrixOutput i)) ≤ matrixRisk B p / 21 := by
  change sSup (Set.range (wordRisk B (posterior B p honest (matrixOutput i)))) ≤ _
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  unfold wordRisk
  rw [honest_step_word B hB p hp]
  push_cast
  rw [← neg_div]
  apply max_le
  · exact div_nonneg (matrixRisk_nonneg hB hp) (by norm_num)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact le_trans (le_max_right _ _) (wordRisk_le_matrixRisk hB hp (i :: w))

theorem matrixRisk_honest_reset (hB : MatrixConditions B) (hp : IsBelief p)
    (hNo : ∀ w : Word, 0 ≤ applyWord B w resetVector 9) :
    matrixRisk B (posterior B p honest 2) = 0 := by
  apply le_antisymm _ (matrixRisk_nonneg hB (posterior_isBelief hB hp honest 2))
  unfold matrixRisk
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  unfold wordRisk
  rw [honest_reset_word B hB p hp]
  apply max_le (le_refl _)
  exact neg_nonpos.mpr (by exact_mod_cast mul_nonneg (readoutScale_pos B hB p hp).le (hNo w))

theorem matrixRisk_mix_le {I : Type*} [Fintype I] (hB : MatrixConditions B)
    (w : I → ℚ) (x : I → Belief) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hx : ∀ i, IsBelief (x i)) :
    matrixRisk B (fun t => ∑ i, w i * x i t) ≤ ∑ i, (w i : ℝ) * matrixRisk B (x i) := by
  have he : (fun t => ∑ i, w i * x i t) - uniformState =
      ∑ i, w i • (x i - uniformState) := by
    funext t
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul]
  unfold matrixRisk
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨v, rfl⟩
  unfold wordRisk
  rw [he, applyWord_sum]
  simp only [applyWord_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Rat.cast_sum, Rat.cast_mul, ← Finset.sum_neg_distrib, ← mul_neg]
  apply max_le
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast hw i) (matrixRisk_nonneg hB (hx i))
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _)
        (wordRisk_le_matrixRisk hB (hx i) v)) (by exact_mod_cast hw i)

end FeedbackGain
