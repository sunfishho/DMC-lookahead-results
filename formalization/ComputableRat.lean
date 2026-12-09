import ComputableInt
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat

/-! Primitive recursive arithmetic on exact rationals, encoded by the
numerator and positive denominator in lowest terms. -/

namespace Rote

def ReducedFraction (p : ℤ × ℕ) : Prop :=
  p.2 ≠ 0 ∧ Nat.gcd p.1.natAbs p.2 = 1

instance : DecidablePred ReducedFraction := fun p =>
  inferInstanceAs (Decidable (p.2 ≠ 0 ∧ Nat.gcd p.1.natAbs p.2 = 1))

theorem reducedFraction_primrec : PrimrecPred ReducedFraction :=
  (Primrec.eq.comp Primrec.snd (Primrec.const 0)).not.and
    (Primrec.eq.comp (Primrec.nat_gcd.comp (Primrec.int_natAbs.comp Primrec.fst) Primrec.snd)
      (Primrec.const 1))

abbrev RatCode := Subtype ReducedFraction

instance : Primcodable RatCode := Primcodable.subtype reducedFraction_primrec

def ratCodeEquiv : ℚ ≃ RatCode where
  toFun q := ⟨(q.num, q.den), q.den_nz, q.reduced⟩
  invFun x := ⟨x.val.1, x.val.2, x.property.1, x.property.2⟩
  left_inv := by rintro ⟨_, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _, _⟩; rfl

end Rote

instance (priority := 1000) : Primcodable ℚ := Primcodable.ofEquiv Rote.RatCode Rote.ratCodeEquiv

namespace Primrec

open Rote

theorem rat_parts : Primrec fun q : ℚ => (q.num, q.den) :=
  Primrec.subtype_val.comp (Primrec.of_equiv : Primrec ratCodeEquiv)

theorem rat_num : Primrec Rat.num := Primrec.fst.comp rat_parts

theorem rat_den : Primrec Rat.den := Primrec.snd.comp rat_parts

theorem rat_of_parts {α : Type*} [Primcodable α] {f : α → ℚ}
    (hnum : Primrec (fun a => (f a).num)) (hden : Primrec (fun a => (f a).den)) :
    Primrec f := by
  apply (Primrec.of_equiv_iff ratCodeEquiv).mp
  exact Primrec.subtype_mk (hnum.pair hden)

theorem rat_mkRat : Primrec₂ mkRat := by
  apply rat_of_parts
  · simp only [Rat.num_mkRat]
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (int_ediv_nat.comp Primrec.fst (nat_gcd.comp Primrec.snd (int_natAbs.comp Primrec.fst)))
  · simp only [Rat.den_mkRat]
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (nat_div.comp Primrec.snd (nat_gcd.comp Primrec.snd (int_natAbs.comp Primrec.fst)))

theorem rat_ofInt : Primrec (fun a : ℤ => (a : ℚ)) := by
  apply rat_of_parts
  · exact Primrec.id
  · exact Primrec.const 1

theorem rat_ofNat : Primrec (fun a : ℕ => (a : ℚ)) :=
  (rat_ofInt.comp int_ofNat).of_eq fun _ => rfl

theorem rat_add : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  have h₁ : Primrec₂ fun a b : ℚ => a.num * (b.den : ℤ) :=
    int_mul.comp₂ (rat_num.comp₂ Primrec₂.left) (int_ofNat.comp₂ (rat_den.comp₂ Primrec₂.right))
  have h₂ : Primrec₂ fun a b : ℚ => b.num * (a.den : ℤ) := h₁.swap
  exact (rat_mkRat.comp₂ (int_add.comp₂ h₁ h₂)
    (nat_mul.comp₂ (rat_den.comp₂ Primrec₂.left) (rat_den.comp₂ Primrec₂.right))).of_eq
    fun a b => (Rat.add_def' a b).symm

theorem rat_mul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) :=
  (rat_mkRat.comp₂ (int_mul.comp₂ (rat_num.comp₂ Primrec₂.left) (rat_num.comp₂ Primrec₂.right))
    (nat_mul.comp₂ (rat_den.comp₂ Primrec₂.left) (rat_den.comp₂ Primrec₂.right))).of_eq
    fun a b => (Rat.mul_def' a b).symm

theorem rat_neg : Primrec ((-·) : ℚ → ℚ) := by
  apply rat_of_parts
  · exact int_neg.comp rat_num
  · exact rat_den

theorem rat_sub : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (rat_add.comp₂ Primrec₂.left (rat_neg.comp₂ Primrec₂.right)).of_eq
    fun _ _ => (sub_eq_add_neg ..).symm

theorem rat_le : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) :=
  (int_le.comp₂
    (int_mul.comp₂ (rat_num.comp₂ Primrec₂.left) (int_ofNat.comp₂ (rat_den.comp₂ Primrec₂.right)))
    (int_mul.comp₂ (rat_num.comp₂ Primrec₂.right) (int_ofNat.comp₂ (rat_den.comp₂ Primrec₂.left)))).of_eq
    fun a b => (Rat.le_iff a b).symm

theorem rat_lt : PrimrecRel ((· < ·) : ℚ → ℚ → Prop) :=
  rat_le.swap.not.of_eq fun _ _ => not_le

theorem rat_abs : Primrec (abs : ℚ → ℚ) :=
  (Primrec.ite (rat_le.comp (Primrec.const 0) Primrec.id) Primrec.id rat_neg).of_eq fun a => by
    by_cases h : 0 ≤ a
    · simp [h, abs_of_nonneg]
    · simp [h, abs_of_neg (lt_of_not_ge h)]

theorem rat_divInt : Primrec₂ Rat.divInt := by
  have h : Primrec₂ (fun (a b : ℤ) => if 0 ≤ b then a else -a) :=
    Primrec.ite (int_le.comp (Primrec.const 0) (Primrec.snd : Primrec (Prod.snd : ℤ × ℤ → ℤ)))
      Primrec.fst (int_neg.comp Primrec.fst)
  refine (rat_mkRat.comp₂ h (int_natAbs.comp₂ Primrec₂.right)).of_eq ?_
  intro a b
  cases b <;> simp [Rat.divInt, Rat.normalize_eq_mkRat]

theorem rat_inv : Primrec ((·⁻¹) : ℚ → ℚ) :=
  (rat_divInt.comp (int_ofNat.comp rat_den) rat_num).of_eq fun a => (Rat.inv_def a).symm

theorem rat_div : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (rat_mul.comp₂ Primrec₂.left (rat_inv.comp₂ Primrec₂.right)).of_eq
    fun _ _ => (div_eq_mul_inv ..).symm

end Primrec
