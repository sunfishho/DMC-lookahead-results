import OperationalConverse
import Mathlib.Analysis.Convex.Jensen

/-! Conditioning on the past states for the nonfeedback converse. At the
start of a step, the genie reveals all preceding states, while the current
state still has a posterior distribution. -/

noncomputable section

namespace FeedbackGain.Operational

open scoped BigOperators

variable {S X Y : Type} [Fintype S] [Fintype Y] [Nonempty S]

def geniePrefixMass {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) : ℝ :=
  ∑ s : S, prefixJoint W P (Fin.snoc h s) y

def genieBelief {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) (s : S) : ℝ :=
  prefixJoint W P (Fin.snoc h s) y / geniePrefixMass W P h y

omit [Nonempty S] in
theorem geniePrefixMass_nonneg {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) : 0 ≤ geniePrefixMass W P h y :=
  Finset.sum_nonneg fun _ _ => prefixJoint_nonneg W P _ _

theorem geniePrefixMass_pos {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) : 0 < geniePrefixMass W P h y := by
  apply Finset.sum_pos
  · intro s _
    exact mul_pos (Finset.prod_pos fun _ _ => hprior _) (Finset.prod_pos fun _ _ => hW _ _ _)
  · exact Finset.univ_nonempty

omit [Nonempty S] in
theorem genieBelief_nonneg {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) (s : S) : 0 ≤ genieBelief W P h y s :=
  div_nonneg (prefixJoint_nonneg W P _ _) (geniePrefixMass_nonneg W P h y)

theorem genieBelief_sum {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) : ∑ s, genieBelief W P h y s = 1 := by
  simp only [genieBelief, ← Finset.sum_div]
  exact div_self (geniePrefixMass_pos W hW hprior P h y).ne'

omit [Nonempty S] in
theorem geniePrefixMass_sum_h {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (y : Word Y n) : ∑ h : Word S n, geniePrefixMass W P h y = policyOutputMass W P y := by
  unfold geniePrefixMass
  rw [← sum_words_succ (fun s => prefixJoint W P s y)]
  rfl

theorem genieBelief_weight {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y n)
    (h : Word S n) (y : Word Y n) (s : S) :
    geniePrefixMass W P h y * genieBelief W P h y s =
      prefixJoint W P (Fin.snoc h s) y := by
  unfold genieBelief
  field_simp [(geniePrefixMass_pos W hW hprior P h y).ne']

theorem genieBelief_average {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y n)
    (h : Word S n) (s : S) :
    ∑ y : Word Y n, geniePrefixMass W P h y * genieBelief W P h y s =
      iidMass W.prior h * W.prior.prob s := by
  simp_rw [genieBelief_weight W hW hprior, prefixJoint, ← Finset.mul_sum,
    pathMass_sum, mul_one]
  simp [iidMass, Fin.prod_univ_castSucc]

omit [Nonempty S] in
theorem geniePrefixMass_sum_y {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (h : Word S n) : ∑ y : Word Y n, geniePrefixMass W P h y = iidMass W.prior h := by
  unfold geniePrefixMass
  rw [Finset.sum_comm]
  simp [prefixJoint, ← Finset.mul_sum, pathMass_sum, iidMass, Fin.prod_univ_castSucc,
    W.prior.sum_one]

/-- Conditional transition row after drawing the fresh next state. -/
def genieTransition {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (s : S) (z : Y) : ℝ :=
  ∑ t : S, W.prior.prob t *
    (W.row (P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y) s).prob z

def genieNextProb {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (z : Y) : ℝ :=
  ∑ s : S, genieBelief W P.dropLast h y s * genieTransition W P h y s z

omit [Nonempty S] in
theorem genieTransition_nonneg {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (s : S) (z : Y) : 0 ≤ genieTransition W P h y s z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (W.prior.nonneg _) (Distribution.nonneg _ _)

omit [Nonempty S] in
theorem genieTransition_sum {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (s : S) : ∑ z, genieTransition W P h y s z = 1 := by
  unfold genieTransition
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Distribution.sum_one, mul_one]

omit [Nonempty S] in
theorem genieNextProb_nonneg {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (z : Y) : 0 ≤ genieNextProb W P h y z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (genieBelief_nonneg W P.dropLast h y _)
    (genieTransition_nonneg W P h y _ z)

theorem geniePrefixMass_snoc {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (s : S) (z : Y) :
    geniePrefixMass W P (Fin.snoc h s) (Fin.snoc y z) =
      geniePrefixMass W P.dropLast h y *
        (genieBelief W P.dropLast h y s * genieTransition W P h y s z) := by
  rw [← mul_assoc, genieBelief_weight W hW hprior]
  unfold geniePrefixMass genieTransition
  simp_rw [prefixJoint_snoc, Fin.snoc_last, Finset.mul_sum, mul_assoc]

theorem genieBelief_snoc {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y (n+1))
    (h : Word S n) (y : Word Y n) (s t : S) (z : Y) :
    genieBelief W P (Fin.snoc h s) (Fin.snoc y z) t =
      W.prior.prob t *
        (W.row (P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y) s).prob z /
          genieTransition W P h y s z := by
  unfold genieBelief
  rw [geniePrefixMass_snoc W hW hprior, ← mul_assoc, genieBelief_weight W hW hprior]
  rw [prefixJoint_snoc, Fin.snoc_last, mul_assoc]
  have hpos : 0 < prefixJoint W P.dropLast (Fin.snoc h s) y :=
    mul_pos (Finset.prod_pos fun _ _ => hprior _) (Finset.prod_pos fun _ _ => hW _ _ _)
  exact mul_div_mul_left _ _ hpos.ne'

theorem genieTransition_pos {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y (n+1)) (h : Word S n) (y : Word Y n) (s : S) (z : Y) :
    0 < genieTransition W P h y s z := by
  exact Finset.sum_pos (fun _ _ => mul_pos (hprior _) (hW _ _ _)) Finset.univ_nonempty

theorem genieBelief_tower {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y (n+1)) (h : Word S n) (y : Word Y n) (s t : S) :
    ∑ z : Y, genieTransition W P h y s z * genieBelief W P (Fin.snoc h s) (Fin.snoc y z) t =
      W.prior.prob t := by
  have hm (z : Y) :
      genieTransition W P h y s z * genieBelief W P (Fin.snoc h s) (Fin.snoc y z) t =
        W.prior.prob t *
          (W.row (P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) t) y) s).prob z := by
    rw [genieBelief_snoc W hW hprior]
    field_simp [(genieTransition_pos W hW hprior P h y s z).ne']
  simp only [hm, ← Finset.mul_sum, Distribution.sum_one, mul_one]

omit [Nonempty S] in
theorem genieBelief_zero (W : StateChannel S X Y) (P : Policy S X Y 0)
    (h : Word S 0) (y : Word Y 0) :
    genieBelief W P h y = W.prior.prob := by
  have hp (s : S) : prefixJoint W P (Fin.snoc h s) y = W.prior.prob s := by
    simp [prefixJoint, iidMass, pathMass]
    change W.prior.prob (Fin.snoc (α := fun _ : Fin 1 => S) h s (Fin.last 0)) = W.prior.prob s
    rw [Fin.snoc_last]
  funext s
  simp [genieBelief, geniePrefixMass, hp, W.prior.sum_one]

theorem genieBelief_floor_of_row_bounds (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (q : Y → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hrow : ∀ x s y, a * q y ≤ (W.row x s).prob y ∧ (W.row x s).prob y ≤ b * q y)
    {n : ℕ} (P : Policy S X Y n) (h : Word S n) (y : Word Y n) (s : S) :
    a / b * W.prior.prob s ≤ genieBelief W P h y s := by
  have hb : 0 < b := ha.trans_le hab
  cases n with
  | zero =>
    rw [genieBelief_zero]
    exact mul_le_of_le_one_left (W.prior.nonneg _) ((div_le_one hb).2 hab)
  | succ n =>
    rw [← Fin.snoc_init_self h, ← Fin.snoc_init_self y, genieBelief_snoc W hW hprior]
    let h' := Fin.init h
    let y' := Fin.init y
    let s' := h (Fin.last n)
    let z := y (Fin.last n)
    have ht := genieTransition_pos W hW hprior P h' y' s' z
    have ht_le : genieTransition W P h' y' s' z ≤ b * q z := by
      unfold genieTransition
      calc
        _ ≤ ∑ t : S, W.prior.prob t * (b * q z) := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hrow _ _ _).2 (W.prior.nonneg t)
        _ = _ := by rw [← Finset.sum_mul, W.prior.sum_one, one_mul]
    apply (le_div_iff₀ ht).2
    calc
      _ ≤ (a / b * W.prior.prob s) * (b * q z) :=
        mul_le_mul_of_nonneg_left ht_le (mul_nonneg (div_nonneg ha.le hb.le) (W.prior.nonneg s))
      _ = W.prior.prob s * (a * q z) := by field_simp [hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow _ _ _).1 (W.prior.nonneg s)

theorem nextOutputProb_genie {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y (n+1))
    (y : Word Y n) (z : Y) :
    nextOutputProb W P y z = ∑ h : Word S n,
      (geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y) *
        genieNextProb W P h y z := by
  rw [nextOutputProb, ← geniePrefixMass_sum_h W P, sum_words_succ]
  simp_rw [geniePrefixMass_snoc W hW hprior, ← Finset.mul_sum]
  simp only [genieNextProb, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem genieNextProb_divergence_bound {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s) (P : Policy S X Y (n+1))
    (q : Distribution Y) (hq : ∀ z, 0 < q.prob z) (y : Word Y n) :
    finiteKL (nextOutputProb W P y) q.prob ≤ ∑ h : Word S n,
      (geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y) *
        finiteKL (genieNextProb W P h y) q.prob := by
  have hout : 0 < policyOutputMass W P.dropLast y := policyOutputMass_pos W hW _ _
  simpa only [← nextOutputProb_genie W hW hprior P y] using
    finiteKL_mix_le (fun h => geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y)
      (fun h => genieNextProb W P h y) q.prob
      (fun h => div_nonneg (geniePrefixMass_nonneg W _ h y) hout.le)
      (by rw [← Finset.sum_div, geniePrefixMass_sum_h, div_self hout.ne'])
      (fun h z => genieNextProb_nonneg W P h y z) hq

def genieStepCost {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (q : Distribution Y) : ℝ :=
  ∑ h : Word S n, ∑ y : Word Y n,
    geniePrefixMass W P.dropLast h y * finiteKL (genieNextProb W P h y) q.prob

theorem blockKL_snoc_le_genie {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y (n+1)) (q : Distribution Y) (hq : ∀ z, 0 < q.prob z) :
    finiteKL (policyOutputMass W P) (iidMass q) ≤
      finiteKL (policyOutputMass W P.dropLast) (iidMass q) + genieStepCost W P q := by
  rw [blockKL_snoc W hW q hq]
  apply add_le_add_right
  unfold genieStepCost
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  have hout := policyOutputMass_pos W hW P.dropLast y
  calc
    _ ≤ policyOutputMass W P.dropLast y * ∑ h : Word S n,
      (geniePrefixMass W P.dropLast h y / policyOutputMass W P.dropLast y) *
        finiteKL (genieNextProb W P h y) q.prob :=
      mul_le_mul_of_nonneg_left (genieNextProb_divergence_bound W hW hprior P q hq y) hout.le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      field_simp [hout.ne']

def genieExpectedPotential {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (φ : (S → ℝ) → ℝ) : ℝ :=
  ∑ h : Word S n, ∑ y : Word Y n, geniePrefixMass W P h y * φ (genieBelief W P h y)

def genieNextPotential {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y (n+1))
    (φ : (S → ℝ) → ℝ) (h : Word S n) (y : Word Y n) : ℝ :=
  ∑ s : S, ∑ z : Y, (genieBelief W P.dropLast h y s * genieTransition W P h y s z) *
    φ (genieBelief W P (Fin.snoc h s) (Fin.snoc y z))

theorem genieExpectedPotential_snoc {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y (n+1)) (φ : (S → ℝ) → ℝ) :
    genieExpectedPotential W P φ =
      ∑ h : Word S n, ∑ y : Word Y n, geniePrefixMass W P.dropLast h y *
        genieNextPotential W P φ h y := by
  unfold genieExpectedPotential genieNextPotential
  rw [sum_words_succ]
  simp_rw [sum_words_succ (α := Y), geniePrefixMass_snoc W hW hprior,
    Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro h _
  exact Finset.sum_comm

def beliefDomain (S : Type) [Fintype S] : Set (S → ℝ) :=
  {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

theorem geniePotential_ge_prior_cond {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y n) (φ : (S → ℝ) → ℝ)
    (hφ : ConvexOn ℝ (beliefDomain S) φ) (h : Word S n) :
    iidMass W.prior h * φ W.prior.prob ≤
      ∑ y : Word Y n, geniePrefixMass W P h y * φ (genieBelief W P h y) := by
  let mass := iidMass W.prior h
  let w (y : Word Y n) := geniePrefixMass W P h y / mass
  have hm : 0 < mass := Finset.prod_pos fun _ _ => hprior _
  have hw (y : Word Y n) : 0 ≤ w y := div_nonneg (geniePrefixMass_nonneg W P h y) hm.le
  have hw_sum : ∑ y, w y = 1 := by
    simp only [w, ← Finset.sum_div, geniePrefixMass_sum_y]
    exact div_self hm.ne'
  have havg : ∑ y : Word Y n, w y • genieBelief W P h y = W.prior.prob := by
    funext s
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      ← Finset.sum_div, genieBelief_average W hW hprior]
    field_simp [show iidMass W.prior h ≠ 0 from hm.ne']
    exact mul_comm _ _
  have hJ := hφ.map_sum_le (t := Finset.univ) (w := w) (p := genieBelief W P h)
    (fun y _ => hw y) hw_sum
    (fun y _ => ⟨genieBelief_nonneg W P h y, genieBelief_sum W hW hprior P h y⟩)
  rw [havg] at hJ
  calc
    _ ≤ mass * ∑ y : Word Y n, w y * φ (genieBelief W P h y) :=
      mul_le_mul_of_nonneg_left hJ hm.le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      unfold w
      field_simp [hm.ne']

theorem genieExpectedPotential_ge_prior {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (P : Policy S X Y n) (φ : (S → ℝ) → ℝ)
    (hφ : ConvexOn ℝ (beliefDomain S) φ) :
    φ W.prior.prob ≤ genieExpectedPotential W P φ := by
  unfold genieExpectedPotential
  calc
    _ = ∑ h : Word S n, iidMass W.prior h * φ W.prior.prob := by
      rw [← Finset.sum_mul, iidMass_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun h _ => geniePotential_ge_prior_cond W hW hprior P φ hφ h

/-- For each state history, either use the pointwise one-use inequality, or
verify baseline divergence and a reset to the prior. Jensen accounts for the
current potential in the reset case. -/
theorem genieStepBound_of_by_history {n : ℕ} (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (q : Distribution Y) (φ : (S → ℝ) → ℝ) (hφ : ConvexOn ℝ (beliefDomain S) φ) (C : ℝ)
    (P : Policy S X Y (n+1))
    (hcases : ∀ h : Word S n,
      (∀ y : Word Y n, finiteKL (genieNextProb W P h y) q.prob + genieNextPotential W P φ h y -
        φ (genieBelief W P.dropLast h y) ≤ C) ∨
      (∀ y : Word Y n, finiteKL (genieNextProb W P h y) q.prob = C ∧
        genieNextPotential W P φ h y = φ W.prior.prob)) :
    genieStepCost W P q + genieExpectedPotential W P φ -
      genieExpectedPotential W P.dropLast φ ≤ C := by
  have hmass : ∑ h : Word S n, ∑ y : Word Y n, geniePrefixMass W P.dropLast h y = 1 := by
    simp only [geniePrefixMass_sum_y, iidMass_sum]
  rw [genieExpectedPotential_snoc W hW hprior]
  unfold genieStepCost genieExpectedPotential
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub]
  calc
    _ ≤ ∑ h : Word S n, ∑ y : Word Y n, geniePrefixMass W P.dropLast h y * C := by
      apply Finset.sum_le_sum
      intro h _
      rcases hcases h with hbound | hbase
      · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbound y)
          (geniePrefixMass_nonneg W _ _ _)
      · simp_rw [fun y => (hbase y).1, fun y => (hbase y).2, mul_sub, mul_add,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hJ := geniePotential_ge_prior_cond W hW hprior P.dropLast φ hφ h
        simp only [← Finset.sum_mul, geniePrefixMass_sum_y]
        linarith only [hJ]
    _ = C := by simp only [← Finset.sum_mul, hmass, one_mul]

omit [Nonempty S] in
theorem genieExpectedPotential_zero (W : StateChannel S X Y) (P : Policy S X Y 0)
    (φ : (S → ℝ) → ℝ) :
    genieExpectedPotential W P φ = φ W.prior.prob := by
  classical
  letI : Unique (Word S 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
  letI : Unique (Word Y 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
  have hp (h : Word S 0) (y : Word Y 0) (s : S) :
      prefixJoint W P (Fin.snoc h s) y = W.prior.prob s := by
    simp [prefixJoint, iidMass, pathMass]
    change W.prior.prob (Fin.snoc (α := fun _ : Fin 1 => S) h s (Fin.last 0)) = W.prior.prob s
    rw [Fin.snoc_last]
  have hm (h : Word S 0) (y : Word Y 0) : geniePrefixMass W P h y = 1 := by
    simp [geniePrefixMass, hp, W.prior.sum_one]
  have hb (h : Word S 0) (y : Word Y 0) : genieBelief W P h y = W.prior.prob := by
    funext s
    simp [genieBelief, hp, hm]
  simp [genieExpectedPotential, hm, hb]

/-- The one-step estimate may be averaged over both histories. This permits
the treatment of baseline inputs by Jensen conditional on the past states. -/
theorem blockGeniePotentialBound (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (φ : (S → ℝ) → ℝ) (C : ℝ)
    (hstep : ∀ n (P : Policy S X Y (n+1)), P.noFeedback →
      genieStepCost W P q + genieExpectedPotential W P φ -
        genieExpectedPotential W P.dropLast φ ≤ C)
    (n : ℕ) (P : Policy S X Y n) (hP : P.noFeedback) :
    finiteKL (policyOutputMass W P) (iidMass q) + genieExpectedPotential W P φ ≤
      n * C + φ W.prior.prob := by
  classical
  induction n with
  | zero =>
    letI : Unique (Word Y 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    have hout (y : Word Y 0) : policyOutputMass W P y = 1 := by
      simp [policyOutputMass, pathMass, iidMass_sum]
    simp [genieExpectedPotential_zero, finiteKL, hout, iidMass]
  | succ n ih =>
    have hpre := ih P.dropLast (Policy.noFeedback_dropLast hP)
    have hnext := blockKL_snoc_le_genie W hW hprior P q hq
    have hs := hstep n P hP
    push_cast
    linarith only [hpre, hnext, hs]

theorem capacity_nonfeedback_le_of_geniePotential (W : StateChannel S X Y)
    (hW : W.fullSupport) (hprior : ∀ s, 0 < W.prior.prob s)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y)
    (φ : (S → ℝ) → ℝ) (hφ : ConvexOn ℝ (beliefDomain S) φ) (C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ n (P : Policy S X Y (n+1)), P.noFeedback →
      genieStepCost W P q + genieExpectedPotential W P φ -
        genieExpectedPotential W P.dropLast φ ≤ C) :
    capacity W false ≤ C := by
  apply capacity_le_of_divergenceBound W false q hq C hC
  intro n P hP
  have hb := blockGeniePotentialBound W hW hprior q hq φ C hstep n P (hP rfl)
  have hφ' := genieExpectedPotential_ge_prior W hW hprior P φ hφ
  linarith

end FeedbackGain.Operational
