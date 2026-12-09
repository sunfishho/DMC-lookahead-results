import RoteTheorem
import RoteWeakThreshold

namespace Rote

/-- Rote, Theorem 1(c), weak cutpoint case. -/
theorem undecidable_PFA18_weak :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAcceptsWeak p)) → False :=
  undecidable_PFA18_weak_of_restrictedPCP RestrictedPCP.solvable_not_computable

/-- The strict cutpoint formulation permitting the empty input word. -/
theorem undecidable_PFA18_any_word :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAcceptsAny p)) → False :=
  undecidable_PFA18_variant RestrictedPCP.solvable_not_computable _ fromRestrictedPCP_any_iff

/-- The weak cutpoint formulation permitting the empty input word. -/
theorem undecidable_PFA18_weak_any_word :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAcceptsWeakAny p)) → False :=
  undecidable_PFA18_variant RestrictedPCP.solvable_not_computable _ fromRestrictedPCP_weakAny_iff

end Rote
