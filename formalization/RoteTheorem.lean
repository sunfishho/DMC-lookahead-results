import RoteComputable
import RestrictedPCPUnconditional

namespace Rote

/-- Rote, Theorem 1(c), strict cutpoint case. With two positive rational
column-stochastic matrices on eighteen states and a rational starting
distribution, strict acceptance above `1/18` is undecidable. -/
theorem undecidable_PFA18 :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAccepts p)) → False :=
  undecidable_PFA18_of_restrictedPCP RestrictedPCP.solvable_not_computable

end Rote
