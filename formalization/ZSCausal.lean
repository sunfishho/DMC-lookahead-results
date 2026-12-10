import ZSChannel
import OperationalZeroSupport
import OperationalBaseline

/-! Causal state information for the binary ZS channel. The encoder may
use the current state and earlier states, with or without output feedback.
Rates are measured in nats. -/

noncomputable section

namespace FeedbackGain.Operational

open scoped BigOperators

variable {S X Y : Type}

/-- A one-step policy is causal when the input depends only on the states
through the current use. -/
def Policy.causal {n : ℕ} (P : Policy S X Y n) : Prop :=
  ∀ i s t y, (∀ j : Fin (i.val + 1), s j.castSucc = t j.castSucc) →
    P.encode i s y = P.encode i t y

theorem Policy.causal_iff_factor {n : ℕ} (P : Policy S X Y n) (dummy : S) :
    P.causal ↔ ∃ encode : (i : Fin n) → Word S (i.val + 1) → Word Y i.val → X,
      ∀ i s y, P.encode i s y = encode i (fun j => s j.castSucc) y := by
  constructor
  · intro h
    refine ⟨fun i s y => P.encode i (Fin.snoc s dummy) y, fun i s y => ?_⟩
    apply h
    intro j
    simp
  · rintro ⟨encode, he⟩ i s t y ht
    rw [he, he, funext ht]

theorem Policy.causal_dropLast {n : ℕ} {P : Policy S X Y (n+1)}
    (hP : P.causal) : P.dropLast.causal :=
  fun i s t y h => hP i.castSucc s t y h

theorem Policy.causal_closed {n : ℕ} {P : Policy S X Y n} (hP : P.causal) : P.closed := by
  intro i s t t' y
  apply hP
  intro j
  change (Fin.snoc s t : Word S (n+1)) ((j.castLE (by omega : i.val+1 ≤ n)).castSucc) =
    (Fin.snoc s t' : Word S (n+1)) ((j.castLE (by omega : i.val+1 ≤ n)).castSucc)
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

variable [Fintype S] [Fintype Y]

/-- The output law for one input rule applied to an independent current state. -/
def strategyProb (W : StateChannel S X Y) (f : S → X) (z : Y) : ℝ :=
  ∑ s, W.prior.prob s * (W.row (f s) s).prob z

theorem strategyProb_sum (W : StateChannel S X Y) (f : S → X) :
    ∑ z, strategyProb W f z = 1 := by
  unfold strategyProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Distribution.sum_one, mul_one]
  exact W.prior.sum_one

theorem strategyProb_nonneg (W : StateChannel S X Y) (f : S → X) (z : Y) :
    0 ≤ strategyProb W f z := by
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (W.prior.nonneg s) ((W.row (f s) s).nonneg z)

private def priorHistoryMass {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (s₀ : S) (h : Word S n) (y : Word Y n) : ℝ :=
  iidMass W.prior h * pathMass (policyStepLaw W P (Fin.snoc h s₀)) y

private theorem priorHistoryMass_sum {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y n) (hP : P.closed) (s₀ : S) (y : Word Y n) :
    ∑ h, priorHistoryMass W P s₀ h y = policyOutputMass W P y :=
  (policyOutputMass_closed W P hP s₀ y).symm

private theorem priorHistoryMass_nonneg {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y n) (s₀ : S) (h : Word S n) (y : Word Y n) :
    0 ≤ priorHistoryMass W P s₀ h y :=
  mul_nonneg (Finset.prod_nonneg fun i _ => W.prior.nonneg (h i))
    (Finset.prod_nonneg fun _ _ => Distribution.nonneg _ _)

private def causalStrategy {n : ℕ} (P : Policy S X Y (n+1)) (s₀ : S)
    (h : Word S n) (y : Word Y n) (s : S) : X :=
  P.encode (Fin.last n) (Fin.snoc (Fin.snoc h s) s₀) y

/-- Before a causal use the current state is independent of the earlier
state and output history. Average the effective strategy row over that
history. -/
private theorem causal_output_snoc {n : ℕ} (W : StateChannel S X Y)
    (P : Policy S X Y (n+1)) (hP : P.causal) (s₀ : S) (y : Word Y n) (z : Y) :
    policyOutputMass W P (Fin.snoc y z) =
      ∑ h : Word S n, priorHistoryMass W P.dropLast s₀ h y *
        strategyProb W (causalStrategy P s₀ h y) z := by
  rw [policyOutputMass_snoc]
  have hlast (s : Word S (n+1)) (t : S) :
      P.encode (Fin.last n) (Fin.snoc s t) y = P.encode (Fin.last n) (Fin.snoc s s₀) y := by
    apply hP
    intro j
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp_rw [hlast]
  have ht (s : Word S (n+1)) :
      (∑ t : S, prefixJoint W P.dropLast s y * W.prior.prob t *
          (W.row (P.encode (Fin.last n) (Fin.snoc s s₀) y) (s (Fin.last n))).prob z) =
        prefixJoint W P.dropLast s y *
          (W.row (P.encode (Fin.last n) (Fin.snoc s s₀) y) (s (Fin.last n))).prob z := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Distribution.sum_one, mul_one]
  simp_rw [ht]
  rw [sum_words_succ]
  apply Finset.sum_congr rfl
  intro h _
  rw [strategyProb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [prefixJoint, priorHistoryMass, causalStrategy, Fin.snoc_last]
  rw [show iidMass W.prior (Fin.snoc h s) = iidMass W.prior h * W.prior.prob s by
    simp [iidMass, Fin.prod_univ_castSucc]]
  rw [pathMass_closed W P.dropLast (Policy.causal_closed (Policy.causal_dropLast hP)) h s s₀ y]
  ring

/-- Capacity with causal state information. The code model agrees with the
one-step model except that every message policy is required to be causal. -/
def CausalAchievable (W : StateChannel S X Y) (fb : Bool) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ m : ℕ, 0 < m ∧ ∃ C : Code S X Y n m,
      C.allowed fb ∧ (∀ i, (C.policy i).causal) ∧
        r * n ≤ Real.log m ∧ C.error W ≤ δ

def causalCapacity (W : StateChannel S X Y) (fb : Bool) : ℝ :=
  sSup {r | CausalAchievable W fb r}

theorem causalCap_le_of_divergenceBound (W : StateChannel S X Y) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n (P : Policy S X Y n), P.causal →
      finiteKL (policyOutputMass W P) (iidMass q) ≤ n * C) :
    causalCapacity W fb ≤ C := by
  apply Real.sSup_le _ hC
  intro r hr
  apply rate_le_of_decoder_bound hr.1
  intro δ hδ
  obtain ⟨N, codes⟩ := hr.2 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm, K, _, hc, hrn, he⟩ := codes n hn
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hb := decoder_success_log_le_div (fun m : Fin m => policyOutputMass W (K.policy m))
    (iidMass q) K.decode (fun m y => policyOutputMass_nonneg W (K.policy m) y)
    (fun m => policyOutputMass_sum W (K.policy m))
    (fun y => Finset.prod_pos fun _ _ => hq _) (iidMass_sum q n)
  have hmean : (∑ i : Fin m, finiteKL (policyOutputMass W (K.policy i)) (iidMass q)) /
      (m : ℝ) ≤ (n : ℝ) * C := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    calc
      _ ≤ ∑ _i : Fin m, (n : ℝ) * C := Finset.sum_le_sum fun i _ =>
        h n (K.policy i) (hc i)
      _ = _ := by simp [mul_comm]
  have hb' : K.success W * Real.log m - Real.log 2 ≤
      (∑ i : Fin m, finiteKL (policyOutputMass W (K.policy i)) (iidMass q)) / (m : ℝ) := by
    simpa [finiteKL, Code.success] using hb
  have hs := hb'.trans hmean
  refine ⟨m, hm, hrn, K.error W, he, ?_⟩
  unfold Code.error
  linarith

omit [Fintype S] [Fintype Y] in
private theorem schedule_causal {n : ℕ} (e : Word X n) :
    (Policy.schedule (S := S) (Y := Y) e).causal :=
  fun _ _ _ _ _ => rfl

/-- A state-blind schedule has the product law of the channel with
the state averaged out. -/
private theorem schedule_productLaw (W : StateChannel S X Y) (s₀ : S)
    {n : ℕ} (e : Word X n) (y : Word Y n) :
    policyOutputMass W (Policy.schedule e) y =
      DMC.wordKernel (fun a => strategyProb W (fun _ => a)) e y := by
  induction n with
  | zero => simp [policyOutputMass, pathMass, iidMass_sum, DMC.wordKernel]
  | succ n ih =>
    let y' : Word Y n := fun j => y j.castSucc
    let e' : Word X n := fun j => e j.castSucc
    have hy : Fin.snoc y' (y (Fin.last n)) = y := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [y']
    rw [← hy, causal_output_snoc W (Policy.schedule e) (schedule_causal e) s₀]
    have hconst (h : Word S n) :
        causalStrategy (Policy.schedule e) s₀ h y' = fun _ => e (Fin.last n) := rfl
    simp_rw [hconst, ← Finset.sum_mul,
      priorHistoryMass_sum W _ (Policy.causal_closed (Policy.causal_dropLast (schedule_causal e)))]
    change policyOutputMass W (Policy.schedule e') y' * _ = _
    rw [ih e' y']
    simp [DMC.wordKernel, Fin.prod_univ_castSucc, y', e']

private theorem schedule_code_error [Fintype X] (W : StateChannel S X Y) (s₀ : S)
    {n m : ℕ} (hm : 0 < m) (e : Fin m → Word X n) (d : Word Y n → Fin m) :
    Code.error W ⟨fun j => Policy.schedule (e j), d⟩ =
      DMC.averageError (fun a => strategyProb W (fun _ => a)) e d := by
  classical
  let K : X → Y → ℝ := fun a => strategyProb W (fun _ => a)
  change 1 - (∑ y, policyOutputMass W (Policy.schedule (e (d y))) y) / (m : ℝ) =
    DMC.averageError K e d
  simp_rw [schedule_productLaw W s₀]
  change 1 - (∑ y, DMC.wordKernel K (e (d y)) y) / (m : ℝ) =
    DMC.averageError K e d
  have hsum (i : Fin m) : ∑ y, DMC.wordKernel K (e i) y = 1 :=
    DMC.sum_wordKernel K (fun _ => strategyProb_sum W _) _
  have hsplit (i : Fin m) (y : Word Y n) :
      DMC.wordKernel K (e i) y * DMC.indicator (d y ≠ i) =
        DMC.wordKernel K (e i) y -
          (if i = d y then DMC.wordKernel K (e i) y else 0) := by
    by_cases h : i = d y <;> simp [h, Ne.symm, DMC.indicator]
  simp only [DMC.averageError, hsplit, Finset.sum_sub_distrib, hsum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

theorem causalAchievable_of_stateBlind_lt_information (W : StateChannel S X Y) (s₀ : S)
    [Fintype X] (fb : Bool) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hW : ∀ x z, 0 < strategyProb W (fun _ => x) z)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < DMC.information p (fun x => strategyProb W (fun _ => x))) :
    CausalAchievable W fb r := by
  refine ⟨hr₀, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := DMC.strict_rate_achievable p (fun x => strategyProb W (fun _ => x))
    hp hp₁ hW (fun _ => strategyProb_sum W _) hr₀ hr δ hδ
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨m, e, d, hm, hR, he⟩ := hN n ((le_max_left N 1).trans hn)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨m, hm, ⟨fun i => Policy.schedule (e i), d⟩, ?_, ?_, (le_div_iff₀ hnR).mp hR, ?_⟩
  · exact fun _ i => Policy.schedule_noFeedback (e i)
  · exact fun i => schedule_causal (e i)
  · exact (schedule_code_error W s₀ hm e d).trans_le he

private theorem causalAchievable_zero (W : StateChannel S X Y) (x : X) (fb : Bool) :
    CausalAchievable W fb 0 := by
  refine ⟨le_rfl, fun δ hδ => ⟨0, fun n _ => ?_⟩⟩
  let e : Word X n := fun _ => x
  let C : Code S X Y n 1 := ⟨fun _ => Policy.schedule e, fun _ => 0⟩
  refine ⟨1, Nat.one_pos, C, fun _ _ => Policy.schedule_noFeedback e,
    fun _ => schedule_causal e, by simp, ?_⟩
  simpa [Code.error, Code.success, C, policyOutputMass_sum] using hδ.le

private theorem causalCap_lower_of_lt [Nonempty Y] (W : StateChannel S X Y) (x : X) (fb : Bool)
    (c : ℝ) (h : ∀ r, 0 ≤ r → r < c → CausalAchievable W fb r) :
    c ≤ causalCapacity W fb := by
  have hbd : BddAbove {r | CausalAchievable W fb r} := by
    apply (achievable_rates_bddAbove W fb).mono
    intro r hr
    refine ⟨hr.1, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := hr.2 δ hδ
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm, C, ha, _, hR, hErr⟩ := hN n hn
    exact ⟨m, hm, C, ha, hR, hErr⟩
  have hz : 0 ≤ causalCapacity W fb := le_csSup hbd (causalAchievable_zero W x fb)
  by_contra! hb
  let r := (c + causalCapacity W fb) / 2
  have hr₀ : 0 ≤ r := by dsimp [r]; linarith
  have hrc : r < c := by dsimp [r]; linarith
  have hh : r ≤ causalCapacity W fb := le_csSup hbd (h r hr₀ hrc)
  dsimp [r] at hh
  linarith

end FeedbackGain.Operational

namespace FeedbackGain.ZS

open Operational
open scoped BigOperators

def causalRate : ℝ := Real.log 2 - Real.binEntropy (1/4)

private theorem causalRate_nonneg : 0 ≤ causalRate :=
  sub_nonneg.mpr Real.binEntropy_le_log_two

private theorem strategyProb_interval (f : Bool → Bool) (z : Bool) :
    1/4 ≤ strategyProb channel f z ∧ strategyProb channel f z ≤ 3/4 := by
  cases h₀ : f false <;> cases h₁ : f true <;> cases z <;>
    norm_num [strategyProb, Fintype.sum_bool, channel_row_prob, h₀, h₁]

private theorem strategyKL_le (f : Bool → Bool) :
    finiteKL (strategyProb channel f) fairBit.prob ≤ causalRate := by
  rw [bitKL_eq _ (strategyProb_sum channel f)]
  apply sub_le_sub_left
  obtain ⟨hl, hh⟩ := strategyProb_interval f true
  let x := strategyProb channel f true
  change Real.binEntropy (1/4) ≤ Real.binEntropy x
  change 1/4 ≤ x at hl
  change x ≤ 3/4 at hh
  by_cases hx : x ≤ 1/2
  · exact Real.binEntropy_strictMonoOn.monotoneOn (by norm_num)
      ⟨(by norm_num : (0 : ℝ) ≤ 1/4).trans hl, by simpa using hx⟩ hl
  · rw [← Real.binEntropy_one_sub x]
    apply Real.binEntropy_strictMonoOn.monotoneOn (by norm_num)
    · constructor <;> norm_num <;> linarith
    · linarith

private theorem causal_stepKL {n : ℕ} (P : Policy Bool Bool Bool (n+1))
    (hP : P.causal) (y : Word Bool n) (hy : 0 < policyOutputMass channel P.dropLast y) :
    finiteKL (nextOutputProb channel P y) fairBit.prob ≤ causalRate := by
  let w (h : Word Bool n) :=
    priorHistoryMass channel P.dropLast false h y / policyOutputMass channel P.dropLast y
  have hw (h : Word Bool n) : 0 ≤ w h :=
    div_nonneg (priorHistoryMass_nonneg channel P.dropLast false h y) hy.le
  have hw₁ : ∑ h, w h = 1 := by
    unfold w
    rw [← Finset.sum_div, priorHistoryMass_sum channel P.dropLast
      (Policy.causal_closed (Policy.causal_dropLast hP)), div_self hy.ne']
  have hnext (z : Bool) : nextOutputProb channel P y z =
      ∑ h, w h * strategyProb channel (causalStrategy P false h y) z := by
    simp only [nextOutputProb, causal_output_snoc channel P hP false, w,
      Finset.sum_div, div_mul_eq_mul_div]
  rw [funext hnext]
  refine (finiteKL_mix_le w (fun h => strategyProb channel (causalStrategy P false h y))
    fairBit.prob hw hw₁ (fun _ => strategyProb_nonneg channel _) fairBit_pos).trans ?_
  calc
    _ ≤ ∑ h, w h * causalRate := Finset.sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_left (strategyKL_le _) (hw h)
    _ = _ := by rw [← Finset.sum_mul, hw₁, one_mul]

private theorem causal_blockKL (n : ℕ) (P : Policy Bool Bool Bool n) (hP : P.causal) :
    finiteKL (policyOutputMass channel P) (iidMass fairBit) ≤ n * causalRate := by
  classical
  induction n with
  | zero =>
    have ho (y : Word Bool 0) : policyOutputMass channel P y = 1 := by
      simp [policyOutputMass, pathMass, iidMass_sum]
    simp [finiteKL, ho, iidMass]
  | succ n ih =>
    rw [blockKL_snoc_zeroSupport channel fairBit fairBit_pos P]
    have hh : (∑ y : Word Bool n, policyOutputMass channel P.dropLast y *
        finiteKL (nextOutputProb channel P y) fairBit.prob) ≤ causalRate := by
      calc
        _ ≤ ∑ y : Word Bool n, policyOutputMass channel P.dropLast y * causalRate := by
          apply Finset.sum_le_sum
          intro y _
          rcases (policyOutputMass_nonneg channel P.dropLast y).eq_or_lt with hy | hy
          · simp [← hy]
          · exact mul_le_mul_of_nonneg_left (causal_stepKL P hP y hy) hy.le
        _ = _ := by rw [← Finset.sum_mul, policyOutputMass_sum, one_mul]
    push_cast
    linarith [ih P.dropLast (Policy.causal_dropLast hP)]

theorem causalCapacity_le (fb : Bool) : causalCapacity channel fb ≤ causalRate :=
  causalCap_le_of_divergenceBound channel fb fairBit fairBit_pos causalRate
    causalRate_nonneg causal_blockKL

private def stateBlindKernel (a z : Bool) : ℝ :=
  strategyProb channel (fun _ => a) z

private theorem stateBlindKernel_eq (a z : Bool) :
    stateBlindKernel a z = if z = a then 3/4 else 1/4 := by
  cases a <;> cases z <;> norm_num [stateBlindKernel, strategyProb, Fintype.sum_bool, channel_row_prob]

private theorem stateBlindKernel_information :
    DMC.information halfPrior stateBlindKernel = causalRate := by
  have hmix (z : Bool) : DMC.outputMass halfPrior stateBlindKernel z = fairBit.prob z := by
    cases z <;> norm_num [DMC.outputMass, halfPrior, Fintype.sum_bool, stateBlindKernel_eq]
  have hKL (a : Bool) : finiteKL (stateBlindKernel a) fairBit.prob = causalRate := by
    rw [bitKL_eq (stateBlindKernel a) (strategyProb_sum channel (fun _ => a))]
    cases a
    · simp [stateBlindKernel_eq, causalRate]
    · have he : stateBlindKernel true true = 3/4 := by simp [stateBlindKernel_eq]
      rw [he, show (3/4 : ℝ) = 1 - 1/4 by norm_num,
        Real.binEntropy_one_sub]
      rfl
  unfold DMC.information DMC.expected DMC.jointMass DMC.informationValue
  rw [Fintype.sum_prod_type]
  simp_rw [hmix, mul_assoc, ← Finset.mul_sum]
  change ∑ a, halfPrior a * finiteKL (stateBlindKernel a) fairBit.prob = causalRate
  simp_rw [hKL]
  rw [← Finset.sum_mul, halfPrior_sum, one_mul]

theorem causalCapacity_eq (fb : Bool) :
    causalCapacity channel fb = Real.log 2 - Real.binEntropy (1/4) := by
  apply le_antisymm (causalCapacity_le fb)
  apply causalCap_lower_of_lt channel false fb causalRate
  intro r hr hrc
  apply causalAchievable_of_stateBlind_lt_information channel false fb
    halfPrior halfPrior_nonneg halfPrior_sum
  · intro x z
    change 0 < stateBlindKernel x z
    rw [stateBlindKernel_eq]
    split <;> norm_num
  · exact hr
  · exact stateBlindKernel_information.symm ▸ hrc

theorem causalCapacity_feedback_eq_nonfeedback :
    causalCapacity channel true = causalCapacity channel false := by
  rw [causalCapacity_eq, causalCapacity_eq]

end FeedbackGain.ZS
