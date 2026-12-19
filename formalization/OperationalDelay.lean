import OperationalClosed
import OperationalConverse

/-! Operational capacity with one-step state lookahead and delayed output feedback. -/

namespace FeedbackGain.Operational

noncomputable section

variable {S X Y : Type} {n d e : ℕ}

/-- At zero-based position `i`, the encoder may use the first `i.val + 1 - d`
outputs. Natural subtraction gives the empty prefix before any feedback arrives. -/
def Policy.delayed (P : Policy S X Y n) (d : ℕ) : Prop :=
  ∀ i s y y', (∀ j : Fin i.val, j.val < i.val + 1 - d → y j = y' j) →
    P.encode i s y = P.encode i s y'

/-- The extensional restriction is equivalent to handing the encoder only
the truncated output history. Arbitrary padding has no effect on its answer. -/
theorem Policy.delayed_iff_prefix (P : Policy S X Y n) (hd : 1 ≤ d) (z : Y) :
    P.delayed d ↔ ∃ f : ∀ i : Fin n, Word S (i.val + 2) → Word Y (i.val + 1 - d) → X,
      ∀ i s y, P.encode i s y = f i s (takeWord (by omega) y) := by
  constructor
  · intro h
    refine ⟨fun i s y => P.encode i s (fun j => if hj : j.val < i.val + 1 - d then y ⟨j.val, hj⟩ else z),
      fun i s y => ?_⟩
    apply h
    intro j hj
    rw [dite_eq_left hj]
    rfl
  · rintro ⟨f, hf⟩ i s y y' h
    rw [hf, hf]
    have he : takeWord (show i.val + 1 - d ≤ i.val by omega) y =
        takeWord (show i.val + 1 - d ≤ i.val by omega) y' :=
      funext fun j => h (j.castLE (by omega)) j.isLt
    rw [he]

theorem Policy.delayed_one (P : Policy S X Y n) : P.delayed 1 := by
  intro i s y y' h
  have he : y = y' := funext fun j => h j (by simp)
  rw [he]

theorem Policy.noFeedback_delayed {P : Policy S X Y n} (hP : P.noFeedback) (d : ℕ) :
    P.delayed d := fun i s y y' _ => hP i s y y'

theorem Policy.delayed_mono {P : Policy S X Y n} (hP : P.delayed d) (he : e ≤ d) :
    P.delayed e := by
  intro i s y y' h
  exact hP i s y y' fun j hj => h j (lt_of_lt_of_le hj (Nat.sub_le_sub_left he _))

theorem Policy.delayed_dropLast {P : Policy S X Y (n+1)} (hP : P.delayed d) :
    P.dropLast.delayed d := fun i s y y' => hP i.castSucc s y y'

/-- At delay two, changing the most recent output cannot affect the current input. -/
theorem Policy.delayed_snoc {P : Policy S X Y (n+2)} (hP : P.delayed 2)
    (s : Word S (n+3)) (y : Word Y n) (z z' : Y) :
    P.encode (Fin.last (n+1)) s (Fin.snoc y z) =
      P.encode (Fin.last (n+1)) s (Fin.snoc y z') := by
  apply hP
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · intro hj
    simp only [Fin.val_last] at hj
    omega
  · intro _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

variable [Fintype S] [Fintype Y]

/-- Delayed feedback with the same terminal-state restriction as `ClosedAchievable`. -/
def DelayedAchievable (W : StateChannel S X Y) (d : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ m : ℕ, 0 < m ∧ ∃ C : Code S X Y n m,
      (∀ a, (C.policy a).delayed d) ∧ (∀ a, (C.policy a).closed) ∧
      r * n ≤ Real.log m ∧ C.error W ≤ δ

/-- Capacity in nats per use at feedback delay `d`. -/
def delayedCapacity (W : StateChannel S X Y) (d : ℕ) : ℝ :=
  sSup {r | DelayedAchievable W d r}

theorem delayedCapacity_one (W : StateChannel S X Y) :
    delayedCapacity W 1 = closedCapacity W true := by
  simp [delayedCapacity, closedCapacity, DelayedAchievable, ClosedAchievable,
    Policy.delayed_one, Code.allowed]

theorem nonfeedback_le_delayedCapacity [Nonempty Y] (W : StateChannel S X Y) (x : X) (d : ℕ) :
    closedCapacity W false ≤ delayedCapacity W d := by
  have hbd : BddAbove {r | DelayedAchievable W d r} := by
    apply (achievable_rates_bddAbove W true).mono
    intro r hr
    refine ⟨hr.1, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := hr.2 δ hδ
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm, C, _, _, hrate, herr⟩ := hN n hn
    exact ⟨m, hm, C, (fun h => Bool.noConfusion h), hrate, herr⟩
  apply csSup_le ⟨0, closedAchievable_zero W x false⟩
  intro r hr
  apply le_csSup hbd
  refine ⟨hr.1, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hr.2 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm, C, ha, hc, hrate, herr⟩ := hN n hn
  exact ⟨m, hm, C, fun a => Policy.noFeedback_delayed (ha rfl a) d, hc, hrate, herr⟩

/-- A divergence bound for delay two bounds rates at every longer delay as well. -/
theorem delayedCapacity_le_of_divergence (W : StateChannel S X Y) {d : ℕ} (hd : 2 ≤ d)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n (P : Policy S X Y n), P.delayed 2 →
      finiteKL (policyOutputMass W P) (iidMass q) ≤ n * C) :
    delayedCapacity W d ≤ C := by
  apply Real.sSup_le _ hC
  intro r hr
  apply rate_le_of_decoder_bound hr.1
  intro δ hδ
  obtain ⟨N, codes⟩ := hr.2 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm, K, ha, _, hrn, he⟩ := codes n hn
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hb := decoder_success_log_le_div (fun i : Fin m => policyOutputMass W (K.policy i))
    (iidMass q) K.decode (fun i y => policyOutputMass_nonneg W (K.policy i) y)
    (fun i => policyOutputMass_sum W (K.policy i))
    (fun y => Finset.prod_pos fun _ _ => hq _) (iidMass_sum q n)
  have hmean : (∑ i : Fin m, finiteKL (policyOutputMass W (K.policy i)) (iidMass q)) /
      (m : ℝ) ≤ (n : ℝ) * C := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    calc
      _ ≤ ∑ _i : Fin m, (n : ℝ) * C := Finset.sum_le_sum fun i _ =>
        h n (K.policy i) (Policy.delayed_mono (ha i) hd)
      _ = _ := by simp [mul_comm]
  refine ⟨m, hm, hrn, K.error W, he, ?_⟩
  rw [Code.error, sub_sub_cancel, ← sub_le_iff_le_add]
  refine le_trans ?_ hmean
  simpa only [finiteKL, Code.success, Fintype.card_fin] using hb

end

end FeedbackGain.Operational
