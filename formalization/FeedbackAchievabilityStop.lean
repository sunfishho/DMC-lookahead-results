import FeedbackAchievability

/-! The feedback policy runs the honest input while a posterior satisfies
the continuation condition. After it fails the condition, the policy uses
the baseline input for the rest of the block. -/

namespace FeedbackGain.Achievability

open Finset

variable {X Y : Type*} [Fintype Y]

def active (keep : X → Prop) : Option X → Prop
  | none => False
  | some x => keep x

instance {keep : X → Prop} [DecidablePred keep] : DecidablePred (active keep) :=
  fun x => match x with
  | none => inferInstanceAs (Decidable False)
  | some z => inferInstanceAs (Decidable (keep z))

noncomputable def choose (keep : X → Prop) [DecidablePred keep]
    {Z : Type*} (running : X → Z) (fallback : Z) : Option X → Z
  | none => fallback
  | some x => if keep x then running x else fallback

noncomputable def stopped (honest : Process X Y) (keep : X → Prop) [DecidablePred keep]
    (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (hqm : ∑ y, q y = 1) : Process (Option X) Y where
  probability := choose keep honest.probability q
  next := choose keep (fun x y => some (honest.next x y)) (fun _ => none)
  nonneg := by
    rintro (_ | x) y
    · exact hq y
    · by_cases h : keep x
      · simpa only [choose, if_pos h] using honest.nonneg x y
      · simpa only [choose, if_neg h] using hq y
  mass := by
    rintro (_ | x)
    · exact hqm
    · by_cases h : keep x
      · simpa only [choose, if_pos h] using honest.mass x
      · simpa only [choose, if_neg h] using hqm

def survives (honest : Process X Y) (keep : X → Prop) (x : X) : List Y → Prop
  | [] => keep x
  | y :: w => keep x ∧ survives honest keep (honest.next x y) w

section

variable (honest : Process X Y) (keep : X → Prop) [DecidablePred keep]
  (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (hqm : ∑ y, q y = 1)

local notation "P" => stopped honest keep q hq hqm

theorem stopped_path (x : X) (w : List Y) (hw : survives honest keep x w) :
    (P).endpoint (some x) w = some (honest.endpoint x w) ∧
    (P).weight (some x) w = honest.weight x w ∧ keep (honest.endpoint x w) := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl, hw⟩
  | cons y w ih =>
    rcases hw with ⟨hx, hw⟩
    have hh := ih (honest.next x y) hw
    simp only [Process.endpoint, Process.weight, stopped, choose, if_pos hx]
    exact ⟨hh.1, congrArg (fun w => honest.probability x y * w) hh.2.1, hh.2.2⟩

theorem stopped_potential_bound (φ : X → ℝ) (D : ℝ) (hφ : ∀ x, keep x → φ x ≤ D)
    (x : Option X) : choose keep φ 0 x ≤ if active keep x then D else 0 := by
  cases x with
  | none => exact le_rfl
  | some x =>
    by_cases h : keep x
    · rw [if_pos (show active keep (some x) from h)]
      simpa only [choose, if_pos h] using hφ x h
    · rw [if_neg (show ¬ active keep (some x) from h)]
      simp only [choose, if_neg h, le_refl]

theorem stopped_survival_bound (kill : Y) (ρ : ℝ)
    (hkill : ∀ x, keep x → ¬ keep (honest.next x kill))
    (hmass : ∀ x, keep x → 1 - ρ ≤ honest.probability x kill) (x : Option X) :
    (P).average (fun z => if active keep z then (1 : ℝ) else 0) x ≤
      if active keep x then ρ else 0 := by
  classical
  cases x with
  | none => simp [Process.average, stopped, choose, active]
  | some x =>
    by_cases hx : keep x
    · rw [if_pos (show active keep (some x) from hx)]
      simp only [Process.average, stopped, choose, active, if_pos hx]
      calc
        _ ≤ ∑ y ∈ univ.erase kill, honest.probability x y := by
          rw [← sum_erase_add _ _ (mem_univ kill)]
          simp only [if_neg (hkill x hx), mul_zero, add_zero]
          exact sum_le_sum fun y _ => by
            by_cases hy : keep (honest.next x y) <;> simp [hy, honest.nonneg]
        _ ≤ _ := by
          have hs := sum_erase_add (s := (univ : Finset Y)) (honest.probability x)
            (mem_univ kill)
          rw [honest.mass] at hs
          linarith [hmass x hx]
    · simp [Process.average, stopped, choose, active, hx]

theorem stopped_excess (C : ℝ) (r φ g : X → ℝ)
    (hone : ∀ x, keep x →
      r x + honest.average (fun z => if keep z then φ z else 0) x - φ x - C = g x)
    (x : Option X) :
    (P).excess (choose keep r C) (choose keep φ 0) C x = choose keep g 0 x := by
  cases x with
  | none => simp [Process.excess, Process.average, choose, stopped]
  | some x =>
    by_cases hx : keep x
    · simpa only [Process.excess, Process.average, stopped, choose, if_pos hx] using hone x hx
    · simp [Process.excess, Process.average, choose, stopped, hx]

theorem stopped_profitable (C D ρ : ℝ) (r φ g : X → ℝ)
    (hone : ∀ x, keep x →
      r x + honest.average (fun z => if keep z then φ z else 0) x - φ x - C = g x)
    (hφ : ∀ x, keep x → φ x ≤ D) (hg : ∀ x, keep x → 0 ≤ g x)
    (kill : Y) (hkill : ∀ x, keep x → ¬ keep (honest.next x kill))
    (hmass : ∀ x, keep x → 1 - ρ ≤ honest.probability x kill)
    (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (x₀ : X) (hinit : φ x₀ = 0) (w : List Y) (hw : survives honest keep x₀ w)
    (hp : 0 < honest.weight x₀ w) (hpos : 0 < g (honest.endpoint x₀ w)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * C < (P).total (choose keep r C) n (some x₀) := by
  have hpath := stopped_path honest keep q hq hqm x₀ w hw
  apply (P).exists_profitable_block (choose keep r C) (choose keep φ 0) C (some x₀)
    (active keep) D ρ hD hρ hρ₁ _ (stopped_potential_bound keep φ D hφ)
    (stopped_survival_bound honest keep q hq hqm kill ρ hkill hmass)
    _ w _ _
  · by_cases h : keep x₀ <;> simp [choose, h, hinit]
  · intro x
    rw [stopped_excess honest keep q hq hqm C r φ g hone]
    cases x with
    | none => exact le_rfl
    | some x => by_cases h : keep x <;> simp [choose, h, hg]
  · rwa [hpath.2.1]
  · rw [hpath.1, stopped_excess honest keep q hq hqm C r φ g hone]
    simpa only [choose, if_pos hpath.2.2] using hpos

end
end FeedbackGain.Achievability
