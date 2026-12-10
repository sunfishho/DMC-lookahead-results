import OperationalBaseline

/-! The final use can ignore the state beyond the block without changing capacity. -/

namespace FeedbackGain.Operational

noncomputable section

variable {S X Y : Type}

private theorem dropLast_concat_constant_one {n : ℕ} (P : Policy S X Y n) (x : X) :
    (P.concat (Policy.constant x 1)).dropLast = P := by
  cases P
  simp [Policy.dropLast, Policy.concat]

theorem Code.pad_one_closed {n m : ℕ} (C : Code S X Y n m) (x : X) (a : Fin m) :
    ((C.pad x 1).policy a).closed := by
  intro i s t t' y
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Code.pad, Policy.inputAt, Policy.concat, Policy.constant]
  · simp only [Code.pad, Policy.inputAt, Policy.concat, Fin.val_castSucc, j.isLt, dite_true]
    rw [prefix_snoc (show j.val + 2 ≤ n + 1 by omega),
      prefix_snoc (show j.val + 2 ≤ n + 1 by omega)]

variable [Fintype S] [Fintype Y]

/-- The decoder ignores the added output, and the original block's marginal
distribution is preserved even when its policy uses the last lookahead. -/
theorem Code.pad_one_error {n m : ℕ} (W : StateChannel S X Y) (C : Code S X Y n m) (x : X) :
    (C.pad x 1).error W = C.error W := by
  classical
  unfold Code.error Code.success
  congr 2
  rw [sum_words_succ]
  simp only [Code.pad]
  have htake (y : Word Y n) (z : Y) :
      takeWord (Nat.le_add_right n 1) (Fin.snoc y z) = y := by
    rw [prefix_snoc (le_refl n)]
    rfl
  simp_rw [htake, policyOutputMass_marginal, dropLast_concat_constant_one]

/-- Achievable rates when each policy ignores the state after the block. -/
def ClosedAchievable (W : StateChannel S X Y) (fb : Bool) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ m : ℕ, 0 < m ∧ ∃ C : Code S X Y n m,
      C.allowed fb ∧ (∀ a, (C.policy a).closed) ∧ r * n ≤ Real.log m ∧ C.error W ≤ δ

noncomputable def closedCapacity (W : StateChannel S X Y) (fb : Bool) : ℝ :=
  sSup {r | ClosedAchievable W fb r}

theorem ClosedAchievable.achievable {W : StateChannel S X Y} {fb : Bool} {r : ℝ}
    (hr : ClosedAchievable W fb r) : Achievable W fb r := by
  refine ⟨hr.1, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hr.2 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm, C, hC, _, hrate, herr⟩ := hN n hn
  exact ⟨m, hm, C, hC, hrate, herr⟩

theorem closedAchievable_zero (W : StateChannel S X Y) (x : X) (fb : Bool) :
    ClosedAchievable W fb 0 := by
  refine ⟨le_rfl, fun δ hδ => ⟨0, fun n _ => ?_⟩⟩
  let C : Code S X Y n 1 := ⟨fun _ => Policy.constant x n, fun _ => 0⟩
  refine ⟨1, Nat.one_pos, C, (fun _ _ => Policy.constant_noFeedback x n),
    (fun _ => Policy.constant_closed x n), ?_, ?_⟩
  · simp
  · simp [Code.error, Code.success, C, policyOutputMass_sum, hδ.le]

/-- Appending one constant use preserves the message set and error. The rate
loss is smaller than any fixed positive gap for sufficiently long blocks. -/
theorem closedAchievable_of_lt (W : StateChannel S X Y) (x : X) (fb : Bool)
    {r r' : ℝ} (hr : Achievable W fb r) (hr' : 0 ≤ r') (hlt : r' < r) :
    ClosedAchievable W fb r' := by
  refine ⟨hr', fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hr.2 δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (r' / (r - r'))
  refine ⟨max N K + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨m, hm, C, hC, hrC, herror⟩ := hN n (by omega)
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hrate : r' * (n + 1 : ℕ) ≤ r * n := by
      have hgap := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hK.trans_le hKn)
      push_cast
      linarith
    exact ⟨m, hm, C.pad x 1, C.pad_allowed x 1 fb hC, C.pad_one_closed x,
      hrate.trans hrC, (C.pad_one_error W x).trans_le herror⟩

theorem closedCapacity_eq_capacity [Nonempty Y] (W : StateChannel S X Y) (x : X) (fb : Bool) :
    closedCapacity W fb = capacity W fb := by
  have hbd := achievable_rates_bddAbove W fb
  have hclosedBd : BddAbove {r | ClosedAchievable W fb r} :=
    hbd.mono (fun _ hr => ClosedAchievable.achievable hr)
  have hzero := closedAchievable_zero W x fb
  apply le_antisymm
  · exact csSup_le ⟨0, hzero⟩ (fun _ hr => le_csSup hbd (ClosedAchievable.achievable hr))
  · apply csSup_le ⟨0, hzero.achievable⟩
    intro r hr
    by_contra! h
    have hnonneg : 0 ≤ closedCapacity W fb := le_csSup hclosedBd hzero
    let r' := (r + closedCapacity W fb) / 2
    have hr' : 0 ≤ r' := by dsimp [r']; linarith
    have hlt : r' < r := by dsimp [r']; linarith
    have hle : r' ≤ closedCapacity W fb :=
      le_csSup hclosedBd (closedAchievable_of_lt W x fb hr hr' hlt)
    dsimp [r'] at hle
    linarith

end

end FeedbackGain.Operational
