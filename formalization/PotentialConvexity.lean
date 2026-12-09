import FeedbackConverse
import Mathlib.Analysis.Convex.Jensen

/-! Convexity of the feedback potential on rational state beliefs. -/

namespace FeedbackGain

set_option maxRecDepth 6000

open Achievability

theorem isBelief_convex : Convex ℚ {p : Belief | IsBelief p} := by
  intro p hp q hq a b ha hb hab
  change IsBelief p at hp
  change IsBelief q at hq
  constructor
  · intro t
    exact add_nonneg (mul_nonneg ha (hp.nonneg t)) (mul_nonneg hb (hq.nonneg t))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hp.mass, hq.mass, mul_one, hab]

theorem matrixRisk_convex (B : Matrices) (hB : MatrixConditions B) :
    ConvexOn ℚ {p : Belief | IsBelief p} (matrixRisk B) := by
  refine ⟨isBelief_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  have hw (i : Fin 2) : 0 ≤ (![a,b] : Fin 2 → ℚ) i := by fin_cases i <;> assumption
  have hx (i : Fin 2) : IsBelief ((![p,q] : Fin 2 → Belief) i) := by fin_cases i <;> assumption
  have hsum : ∑ i : Fin 2, (![a,b] : Fin 2 → ℚ) i = 1 := by simpa [Fin.sum_univ_two] using hab
  have hm := matrixRisk_mix_le hB ![a,b] ![p,q] hw hsum hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  change matrixRisk B (a • p + b • q) ≤ (a : ℝ) * matrixRisk B p + (b : ℝ) * matrixRisk B q
  exact hm

theorem mean_smul_add (a b : ℚ) (p q : Belief) :
    mean (a • p + b • q) = a * mean p + b * mean q := by
  unfold mean
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h (c : ℚ) (x : Belief) :
      (∑ i, stateLabel i * (c * x i)) = c * ∑ i, stateLabel i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, h]

theorem meanPotential_convex :
    ConvexOn ℚ {p : Belief | IsBelief p} (fun p => potentialF (mean p : ℝ)) := by
  refine ⟨isBelief_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  have har : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbr : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have habr : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have h := potentialF_convex.2 (mean_mem_interval hp) (mean_mem_interval hq) har hbr habr
  change potentialF (mean (a • p + b • q) : ℝ) ≤
    (a : ℝ) * potentialF (mean p : ℝ) + (b : ℝ) * potentialF (mean q : ℝ)
  rw [mean_smul_add]
  push_cast
  exact h

theorem augmentedPotential_convex (B : Matrices) (hB : MatrixConditions B) :
    ConvexOn ℚ {p : Belief | IsBelief p} (augmentedPotential B) := by
  refine ⟨isBelief_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  have har : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbr : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have habr : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hz : (a : ℝ) * potentialF 0 + (b : ℝ) * potentialF 0 = potentialF 0 := by
    rw [← add_mul, habr, one_mul]
  have hF := meanPotential_convex.2 hp hq ha hb hab
  have hR := (matrixRisk_convex B hB).2 hp hq ha hb hab
  change potentialF (mean (a • p + b • q) : ℝ) ≤
    (a : ℝ) * potentialF (mean p : ℝ) + (b : ℝ) * potentialF (mean q : ℝ) at hF
  change matrixRisk B (a • p + b • q) ≤
    (a : ℝ) * matrixRisk B p + (b : ℝ) * matrixRisk B q at hR
  let f (v : Belief) : ℝ := potentialF (mean v : ℝ) + riskAdjustment B v
  have hf : f (a • p + b • q) ≤ (a : ℝ) * f p + (b : ℝ) * f q := by
    have hr := mul_le_mul_of_nonneg_left hR riskCoefficient_nonneg
    unfold f riskAdjustment
    nlinarith
  have hm : max (potentialF 0) (f (a • p + b • q)) ≤
        (a : ℝ) * max (potentialF 0) (f p) + (b : ℝ) * max (potentialF 0) (f q) := by
    apply max_le
    · have h₁ := mul_le_mul_of_nonneg_left (le_max_left (potentialF 0) (f p)) har
      have h₂ := mul_le_mul_of_nonneg_left (le_max_left (potentialF 0) (f q)) hbr
      linarith only [h₁, h₂, hz]
    · exact hf.trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) har)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hbr))
  change max (potentialF 0) (f (a • p + b • q)) - potentialF 0 ≤
    (a : ℝ) * (max (potentialF 0) (f p) - potentialF 0) +
      (b : ℝ) * (max (potentialF 0) (f q) - potentialF 0)
  linarith only [hm, hz]

end FeedbackGain
