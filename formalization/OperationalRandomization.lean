import Operational

/-! Finite random choices of a length-`n` code, sampled independently of
the uniform message and the channel. Independent finite encoder and decoder
seeds form one such choice on their product. -/

noncomputable section

namespace FeedbackGain.Operational

open Finset

variable {S X Y I : Type} [Fintype S] [Fintype Y] [Fintype I] {n m : ℕ}

structure RandomizedCode (S X Y I : Type) [Fintype I] (n m : ℕ) where
  seed : Distribution I
  code : I → Code S X Y n m

def RandomizedCode.error (W : StateChannel S X Y) (K : RandomizedCode S X Y I n m) : ℝ :=
  ∑ i, K.seed.prob i * (K.code i).error W

/-- Some fixed seed attains average error no larger than the mixture. -/
theorem RandomizedCode.exists_error_le (W : StateChannel S X Y)
    (K : RandomizedCode S X Y I n m) :
    ∃ i, (K.code i).error W ≤ K.error W := by
  classical
  by_contra! h
  have hsome : ∃ i, 0 < K.seed.prob i := by
    by_contra! hnone
    have hzero (i : I) : K.seed.prob i = 0 :=
      le_antisymm (hnone i) (K.seed.nonneg i)
    have hmass := K.seed.sum_one
    simp only [hzero, sum_const_zero] at hmass
    exact zero_ne_one hmass
  obtain ⟨i, hi⟩ := hsome
  have hpos : 0 < ∑ j, K.seed.prob j * ((K.code j).error W - K.error W) :=
    sum_pos' (fun j _ => mul_nonneg (K.seed.nonneg j) (sub_pos.mpr (h j)).le)
      ⟨i, mem_univ i, mul_pos hi (sub_pos.mpr (h i))⟩
  have hzero : (∑ j, K.seed.prob j * ((K.code j).error W - K.error W)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, K.seed.sum_one, one_mul,
      RandomizedCode.error, sub_self]
  exact (lt_irrefl 0) (hzero ▸ hpos)

def RandomizedAchievable (W : StateChannel S X Y) (fb : Bool) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℕ, ∃ K : RandomizedCode S X Y (Fin k) n m,
      (∀ i, (K.code i).allowed fb) ∧ r * n ≤ Real.log m ∧ K.error W ≤ δ

theorem randomizedAchievable_iff (W : StateChannel S X Y) (fb : Bool) (r : ℝ) :
    RandomizedAchievable W fb r ↔ Achievable W fb r := by
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm, k, K, hK, hrate, he⟩ := hN n hn
    obtain ⟨i, hi⟩ := K.exists_error_le W
    exact ⟨m, hm, K.code i, hK i, hrate, hi.trans he⟩
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm, C, hC, hrate, he⟩ := hN n hn
    let d : Distribution (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    refine ⟨m, hm, 1, ⟨d, fun _ => C⟩, fun _ => hC, hrate, ?_⟩
    simpa [RandomizedCode.error, d] using he

theorem randomizedCapacity_eq (W : StateChannel S X Y) (fb : Bool) :
    sSup {r | RandomizedAchievable W fb r} = capacity W fb := by
  unfold capacity
  congr 1
  exact Set.ext fun r => randomizedAchievable_iff W fb r

end FeedbackGain.Operational
