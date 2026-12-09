import TableMixtures
import BoundsKL

/-! An adjusted one-use divergence bound on deterministic input tables
extends to stochastic tables by convexity and posterior reweighting. -/

namespace FeedbackGain

theorem mixedAdjusted_le {B : Matrices} (hB : MatrixConditions B) {p : Belief}
    (hp : IsBelief p) (k : StochasticTable) (hn : ∀ j x, 0 ≤ k j x)
    (hk : ∀ j, ∑ x, k j x = 1)
    {U : Set Belief} {φ : Belief → ℝ} (hφ : ConvexOn ℚ U φ)
    (hU : ∀ (f : InputTable) (y : Output), posterior B p f y ∈ U) {C : ℝ}
    (hstep : ∀ f : InputTable,
      relEntropy (fun y => (outputMass B p f y : ℝ)) (fun y => (Q y : ℝ)) +
        (∑ y, (outputMass B p f y : ℝ) * φ (posterior B p f y)) - φ p ≤ C) :
    relEntropy (fun y => (mixedOutputMass B p k y : ℝ)) (fun y => (Q y : ℝ)) +
      (∑ y, (mixedOutputMass B p k y : ℝ) * φ (mixedPosterior B p k y)) - φ p ≤ C := by
  let f (a : TableChoice) : InputTable := fun s t => a (s,t)
  let w (a : TableChoice) : ℝ := tableMixWeight k a
  let m (a : TableChoice) (y : Output) : ℝ := outputMass B p (f a) y
  let M (y : Output) : ℝ := mixedOutputMass B p k y
  let z (a : TableChoice) (y : Output) := posterior B p (f a) y
  let q (y : Output) : ℝ := Q y
  have hw (a) : 0 ≤ w a := Rat.cast_nonneg.mpr (tableMixWeight_nonneg k hn a)
  have hs : ∑ a, w a = 1 := by
    change (∑ a : TableChoice, ((tableMixWeight k a) : ℝ)) = 1
    rw [← Rat.cast_sum, tableMixWeight_sum k hk, Rat.cast_one]
  have hq (y) : 0 < q y := Rat.cast_pos.mpr (Q_pos y)
  have hm (a y) : 0 ≤ m a y := Rat.cast_nonneg.mpr (outputMass_pos hB hp (f a) y).le
  have hMeq : M = fun y => ∑ a, w a * m a y := by
    funext y
    change (mixedOutputMass B p k y : ℝ) = _
    rw [mixedOutputMass_eq B p k hk y]
    simp only [Rat.cast_sum, Rat.cast_mul, w, m, f]
  have hD : relEntropy M q ≤ ∑ a, w a * relEntropy (m a) q := by
    rw [hMeq]
    exact relEntropy_mixture_le w m q hw hs hq hm
  have hP : (∑ y, M y * φ (mixedPosterior B p k y)) ≤
      ∑ a, w a * ∑ y, m a y * φ (z a y) := by
    calc
      _ ≤ ∑ y, ∑ a, w a * (m a y * φ (z a y)) :=
        Finset.sum_le_sum fun y _ =>
          mixedPosterior_perspective_le hB hp k hn hk y hφ (fun a => hU (f a) y)
      _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
  change relEntropy M q + (∑ y, M y * φ (mixedPosterior B p k y)) - φ p ≤ C
  calc
    _ ≤ (∑ a, w a * relEntropy (m a) q) +
        (∑ a, w a * ∑ y, m a y * φ (z a y)) - φ p :=
      sub_le_sub_right (add_le_add hD hP) _
    _ = ∑ a, w a * (relEntropy (m a) q + (∑ y, m a y * φ (z a y)) - φ p) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul _ _ (φ p), hs, one_mul]
    _ ≤ ∑ a, w a * C := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hstep (f a)) (hw a)
    _ = C := by rw [← Finset.sum_mul, hs, one_mul]

end FeedbackGain
