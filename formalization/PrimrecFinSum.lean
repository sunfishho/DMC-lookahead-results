import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Basic

/-! Closure of primitive recursion under fixed finite sums and tuples. -/

namespace Primcodable

instance matrixFin {m n : ℕ} {β : Type*} [Primcodable β] :
    Primcodable (Matrix (Fin m) (Fin n) β) :=
  inferInstanceAs (Primcodable (Fin m → Fin n → β))

end Primcodable

namespace Primrec

theorem finTuple_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {n : ℕ} {f : α → Fin n → β} :
    Primrec f ↔ ∀ i, Primrec (fun a => f a i) := by
  constructor
  · intro h i
    exact fin_app.comp h (const i)
  · intro h
    exact fin_curry.2 (fin_curry₁.2 h).swap

theorem finset_sum_fixed {α β ι : Type*} [Primcodable α] [Primcodable β]
    [AddCommMonoid β] (hadd : Primrec₂ ((· + ·) : β → β → β))
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Primrec (f i)) :
    Primrec (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (const 0 : Primrec (fun _ : α => (0 : β)))
  | @insert i s hi ih =>
    have h₁ := hf i (Finset.mem_insert_self i s)
    have h₂ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hadd.comp h₁ h₂

theorem fintype_sum_fixed {α β ι : Type*} [Primcodable α] [Primcodable β]
    [Fintype ι] [AddCommMonoid β] (hadd : Primrec₂ ((· + ·) : β → β → β))
    {f : ι → α → β} (hf : ∀ i, Primrec (f i)) :
    Primrec (fun a => ∑ i, f i a) :=
  finset_sum_fixed hadd Finset.univ (fun i _ => hf i)

end Primrec
