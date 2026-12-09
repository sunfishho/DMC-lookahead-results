import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The one-extra-coordinate initialization used in the channel paper's
    reduction from the stochastic matrix threshold problem. -/

namespace FeedbackGain

open scoped Matrix

abbrev PfaVector := Fin 18 → ℚ
abbrev ProductVector := PfaVector × ℚ

def seed : ProductVector := (0, 58)

def insertStart (P : Matrix (Fin 18) (Fin 18) ℚ) (ξ : PfaVector)
    (z : ProductVector) : ProductVector :=
  (P *ᵥ (z.1 + z.2 • ξ), 0)

def readout (z : ProductVector) : ℚ := z.1 0 - (∑ i, z.1 i)/18 - z.2

theorem seed_readout : readout seed = -58 := by norm_num [seed, readout]

def runPfa (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ) (w : List (Fin 2))
    (x : PfaVector) : PfaVector := w.foldl (fun x i => P i *ᵥ x) x

def runProduct (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ) (ξ : PfaVector)
    (w : List (Fin 2)) (z : ProductVector) : ProductVector :=
  w.foldl (fun z i => insertStart (P i) ξ z) z

theorem runPfa_smul (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ)
    (w : List (Fin 2)) (r : ℚ) (x : PfaVector) :
    runPfa P w (r • x) = r • runPfa P w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change runPfa P w (P i *ᵥ (r • x)) = r • runPfa P w (P i *ᵥ x)
    rw [Matrix.mulVec_smul, ih]

theorem runProduct_zero (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ) (ξ : PfaVector)
    (w : List (Fin 2)) (x : PfaVector) :
    runProduct P ξ w (x, 0) = (runPfa P w x, 0) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simpa [runProduct, runPfa, insertStart] using ih (P i *ᵥ x)

theorem runProduct_cons (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ) (ξ : PfaVector)
    (i : Fin 2) (w : List (Fin 2)) :
    runProduct P ξ (i :: w) seed = ((58 : ℚ) • runPfa P (i :: w) ξ, 0) := by
  change runProduct P ξ w (insertStart (P i) ξ seed) = _
  simp only [insertStart, seed, zero_add, Matrix.mulVec_smul, runProduct_zero, runPfa_smul]
  rfl

theorem runPfa_sum (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ)
    (hcol : ∀ i j, ∑ k, P i k j = 1) (w : List (Fin 2)) (x : PfaVector) :
    ∑ k, runPfa P w x k = ∑ k, x k := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change (∑ k, runPfa P w (P i *ᵥ x) k) = _
    rw [ih]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]

theorem readout_pos_iff (P : Fin 2 → Matrix (Fin 18) (Fin 18) ℚ)
    (hcol : ∀ i j, ∑ k, P i k j = 1) (ξ : PfaVector) (hξ : ∑ k, ξ k = 1)
    (w : List (Fin 2)) :
    0 < readout (runProduct P ξ w seed) ↔
      w ≠ [] ∧ 1/18 < runPfa P w ξ 0 := by
  cases w with
  | nil => simp [runProduct, seed_readout]
  | cons i w =>
    rw [runProduct_cons]
    have hm := runPfa_sum P hcol (i :: w) ξ
    simp only [readout, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hm, hξ, mul_one, sub_zero]
    constructor
    · intro h
      exact ⟨List.cons_ne_nil _ _, by linarith⟩
    · rintro ⟨_, h⟩
      linarith

end FeedbackGain
