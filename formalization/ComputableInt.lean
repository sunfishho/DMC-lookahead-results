import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Primitive recursive operations on integers with Mathlib's standard
encoding, and on natural greatest common divisors. -/

namespace Primrec

open Encodable

@[simp] private theorem encode_int_ofNat (a : ℕ) : encode (Int.ofNat a) = Nat.bit false a := rfl

@[simp] private theorem encode_int_negSucc (a : ℕ) : encode (Int.negSucc a) = Nat.bit true a := rfl

theorem int_ofNat : Primrec Int.ofNat := by
  apply encode_iff.mp
  exact nat_double.of_eq (fun _ => rfl)

theorem int_negSucc : Primrec Int.negSucc :=
  encode_iff.mp (by simpa [Nat.bit] using nat_double_succ)

private def intNegBit (z : ℤ) : Bool := (encode z).bodd
private def intHalfCode (z : ℤ) : ℕ := (encode z).div2

private theorem prim_intNegBit : Primrec intNegBit := nat_bodd.comp Primrec.encode
private theorem prim_intHalfCode : Primrec intHalfCode := nat_div2.comp Primrec.encode

@[simp] private theorem intNegBit_ofNat (a : ℕ) : intNegBit (a : ℤ) = false := by
  change (encode (Int.ofNat a)).bodd = false
  rw [encode_int_ofNat, Nat.bodd_bit]

@[simp] private theorem intNegBit_negSucc (a : ℕ) : intNegBit (.negSucc a) = true := by
  simp [intNegBit, Nat.bodd_bit]

@[simp] private theorem intHalfCode_ofNat (a : ℕ) : intHalfCode (a : ℤ) = a := by
  change (encode (Int.ofNat a)).div2 = a
  rw [encode_int_ofNat, Nat.div2_bit]

@[simp] private theorem intHalfCode_negSucc (a : ℕ) : intHalfCode (.negSucc a) = a := by
  simp [intHalfCode, Nat.div2_bit]

theorem int_cases {α : Type*} [Primcodable α] {f : ℤ → α}
    (hp : Primrec (f ∘ Int.ofNat)) (hn : Primrec (f ∘ Int.negSucc)) : Primrec f := by
  refine (Primrec.cond prim_intNegBit (hn.comp prim_intHalfCode)
    (hp.comp prim_intHalfCode)).of_eq ?_
  intro z
  cases z <;> simp

theorem int_natAbs : Primrec Int.natAbs :=
  int_cases Primrec.id succ

private def posPart : ℤ → ℕ
  | .ofNat a => a
  | .negSucc _ => 0

private def negPart : ℤ → ℕ
  | .ofNat _ => 0
  | .negSucc a => a + 1

private theorem prim_posPart : Primrec posPart := int_cases Primrec.id (Primrec.const 0)
private theorem prim_negPart : Primrec negPart := int_cases (Primrec.const 0) succ

private theorem int_eq_parts (z : ℤ) : z = (posPart z : ℤ) - (negPart z : ℤ) := by
  cases z <;> simp [posPart, negPart, Int.negSucc_eq]

theorem int_subNatNat : Primrec₂ Int.subNatNat :=
  (Primrec.ite (nat_lt.comp fst snd) (int_negSucc.comp (pred.comp (nat_sub.comp snd fst)))
    (int_ofNat.comp (nat_sub.comp fst snd))).to₂.of_eq fun a b => by
      by_cases h : a < b
      · simp [h, Int.subNatNat_of_lt h]
      · simp [h, Int.subNatNat_of_le (Nat.le_of_not_gt h)]

theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  (int_subNatNat.comp₂ (nat_add.comp (prim_posPart.comp fst) (prim_posPart.comp snd)).to₂
    (nat_add.comp (prim_negPart.comp fst) (prim_negPart.comp snd)).to₂).of_eq fun a b => by
      rw [Int.subNatNat_eq_coe]
      conv_rhs => rw [int_eq_parts a, int_eq_parts b]
      push_cast
      ring

theorem int_neg : Primrec ((-·) : ℤ → ℤ) :=
  (int_subNatNat.comp prim_negPart prim_posPart).of_eq fun a => by
    rw [Int.subNatNat_eq_coe]
    conv_rhs => rw [int_eq_parts a]
    ring

theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let p₁ := prim_posPart.comp (fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
  let p₂ := prim_posPart.comp (snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
  let n₁ := prim_negPart.comp (fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
  let n₂ := prim_negPart.comp (snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
  exact (int_subNatNat.comp
    (nat_add.comp (nat_mul.comp p₁ p₂) (nat_mul.comp n₁ n₂))
    (nat_add.comp (nat_mul.comp p₁ n₂) (nat_mul.comp n₁ p₂))).to₂.of_eq fun a b => by
      rw [Int.subNatNat_eq_coe]
      conv_rhs => rw [int_eq_parts a, int_eq_parts b]
      push_cast
      ring

theorem int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  (nat_le.comp₂ (nat_add.comp (prim_posPart.comp fst) (prim_negPart.comp snd)).to₂
    (nat_add.comp (prim_posPart.comp snd) (prim_negPart.comp fst)).to₂).of_eq fun a b => by
      change posPart a + negPart b ≤ posPart b + negPart a ↔ a ≤ b
      rw [← Int.ofNat_le, Int.natCast_add, Int.natCast_add]
      conv_rhs => rw [int_eq_parts a, int_eq_parts b]
      omega

theorem int_ediv_nat : Primrec₂ (fun (a : ℤ) (b : ℕ) => a / (b : ℤ)) := by
  let q := nat_div.comp (prim_intHalfCode.comp (fst : Primrec (Prod.fst : ℤ × ℕ → ℤ))) snd
  exact (Primrec.cond (prim_intNegBit.comp fst)
    (Primrec.ite (Primrec.eq.comp snd (Primrec.const 0)) (Primrec.const 0) (int_negSucc.comp q))
    (int_ofNat.comp q)).to₂.of_eq fun a b => by
      cases a with
      | ofNat a =>
        change (bif intNegBit (a : ℤ) then _ else _) = _
        simp only [intNegBit_ofNat, Bool.cond_false]
        change Int.ofNat (intHalfCode (a : ℤ) / b) = (a : ℤ) / (b : ℤ)
        rw [intHalfCode_ofNat]
        rfl
      | negSucc a =>
        cases b with
        | zero => simp
        | succ b =>
          simp only [intNegBit_negSucc, intHalfCode_negSucc,
            Bool.cond_true, Nat.succ_ne_zero, if_false]
          rfl

theorem nat_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (Primrec.const 0)).primrecRel.of_eq
    (fun _ _ => Nat.dvd_iff_mod_eq_zero.symm)

theorem nat_gcd : Primrec₂ Nat.gcd := by
  have h : PrimrecRel fun (x : ℕ × ℕ) (i : ℕ) => i ∣ x.1 ∧ i ∣ x.2 :=
    PrimrecPred.and (nat_dvd.comp snd (fst.comp fst)) (nat_dvd.comp snd (snd.comp fst))
  refine (nat_findGreatest (nat_add.comp fst snd) h).to₂.of_eq ?_
  intro a b
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨?_, fun _ => ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩, ?_⟩
  · by_cases ha : a = 0
    · simp [ha]
    · exact le_trans (Nat.gcd_le_left _ (Nat.pos_of_ne_zero ha)) (Nat.le_add_right _ _)
  · intro n hlt hb hd
    have hpos : 0 < a.gcd b := by
      by_contra hh
      have hg : a.gcd b = 0 := Nat.eq_zero_of_not_pos hh
      have ha : a = 0 := by simpa [hg] using Nat.gcd_dvd_left a b
      have hbb : b = 0 := by simpa [hg] using Nat.gcd_dvd_right a b
      omega
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hpos (Nat.dvd_gcd hd.1 hd.2))

end Primrec
