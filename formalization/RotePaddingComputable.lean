import RotePadding
import Mathlib.Computability.Primrec.List

/-! The two-coordinate padding uses only fixed finite sums and rational
arithmetic. The lemmas take the arithmetic's primitive recursiveness as
hypotheses, so they apply to any suitable encoding of the rationals. -/

namespace Rote

section

variable {α : Type*} [Primcodable α] [Primcodable ℚ]
variable {n : ℕ}

private theorem prim_finSum (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    {f : α → Fin n → ℚ} (hf : ∀ i, Primrec fun x => f x i) :
    Primrec fun x => ∑ i, f x i := by
  induction n with
  | zero => simpa using (Primrec.const (α := α) (0 : ℚ))
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact hadd.comp (hf 0) (ih (fun i => hf i.succ))

private theorem prim_padEmbed (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r))
    {v : α → Fin n → ℚ} (hv : ∀ i, Primrec fun x => v x i) (i : Fin (n+2)) :
    Primrec fun x => padEmbed (v x) i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [padEmbed_old] using hv j
  · intro j
    fin_cases j
    · change Primrec fun x => padEmbed (v x) (Fin.natAdd n 0)
      simp only [padEmbed_balance, mass]
      exact hneg.comp (prim_finSum hadd hv)
    · change Primrec fun x => padEmbed (v x) (Fin.natAdd n 1)
      simpa only [padEmbed_last] using (Primrec.const (α := α) (0 : ℚ))

private theorem prim_padColumn (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r))
    {A : α → Matrix (Fin n) (Fin n) ℚ} (hA : ∀ i j, Primrec fun x => A x i j)
    (i : Fin n) (j : Fin (n+2)) :
    Primrec fun x => padColumn (A x) j i := by
  refine Fin.addCases ?_ ?_ j
  · intro k
    simpa only [padColumn_old] using hA i k
  · intro k
    fin_cases k
    · change Primrec fun x => padColumn (A x) (Fin.natAdd n 0) i
      simpa only [padColumn_balance] using (Primrec.const (α := α) (0 : ℚ))
    · change Primrec fun x => padColumn (A x) (Fin.natAdd n 1) i
      simp only [padColumn_last]
      exact hneg.comp (prim_finSum hadd (hA i))

private theorem prim_padLinear (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r))
    {A : α → Matrix (Fin n) (Fin n) ℚ} (hA : ∀ i j, Primrec fun x => A x i j)
    (i j : Fin (n+2)) : Primrec fun x => padLinear (A x) i j :=
  prim_padEmbed hadd hneg (fun k => prim_padColumn hadd hneg hA k j) i

private theorem prim_padMatrixBound (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r)) (habs : Primrec (fun r : ℚ => |r|))
    {A : α → Bool → Matrix (Fin n) (Fin n) ℚ}
    (hA : ∀ b i j, Primrec fun x => A x b i j) :
    Primrec fun x => padMatrixBound (A x) := by
  have hterm (b : Bool) : Primrec fun x => ∑ i, ∑ j, |padLinear (A x b) i j| :=
    prim_finSum hadd fun i => prim_finSum hadd fun j =>
      habs.comp (prim_padLinear hadd hneg (hA b) i j)
  simp only [padMatrixBound, Fintype.sum_bool]
  exact hadd.comp (hterm true) (hterm false)

private theorem prim_padVectorBound (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r)) (habs : Primrec (fun r : ℚ => |r|))
    {v : α → Fin n → ℚ} (hv : ∀ i, Primrec fun x => v x i) :
    Primrec fun x => padVectorBound (v x) :=
  prim_finSum hadd fun i => habs.comp (prim_padEmbed hadd hneg hv i)

private theorem prim_padShrink (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hdiv : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ)) {M : α → ℚ} (hM : Primrec M) :
    Primrec fun x => padShrink n (M x) :=
  hdiv.comp (Primrec.const (1 / ((n+2 : ℕ) : ℚ))) (hadd.comp hM (Primrec.const 1))

/-- Each entry of the padded stochastic matrix is primitive recursive in
any parameter from which the input matrix entries are primitive recursive. -/
theorem prim_padMatrix (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hmul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ))
    (hdiv : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r)) (habs : Primrec (fun r : ℚ => |r|))
    {A : α → Bool → Matrix (Fin n) (Fin n) ℚ}
    (hA : ∀ b i j, Primrec fun x => A x b i j) (b : Bool) (i j : Fin (n+2)) :
    Primrec fun x => padMatrix (A x) b i j :=
  hadd.comp (Primrec.const _) (hmul.comp
    (prim_padShrink hadd hdiv (prim_padMatrixBound hadd hneg habs hA))
    (prim_padLinear hadd hneg (hA b) i j))

/-- Each coordinate of the padded starting distribution is primitive
recursive in the same sense. -/
theorem prim_padStart (hadd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ))
    (hmul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ))
    (hdiv : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ))
    (hneg : Primrec (fun r : ℚ => -r)) (habs : Primrec (fun r : ℚ => |r|))
    {v : α → Fin n → ℚ} (hv : ∀ i, Primrec fun x => v x i) (i : Fin (n+2)) :
    Primrec fun x => padStart (v x) i :=
  hadd.comp (Primrec.const _) (hmul.comp
    (prim_padShrink hadd hdiv (prim_padVectorBound hadd hneg habs hv))
    (prim_padEmbed hadd hneg hv i))

end

end Rote
