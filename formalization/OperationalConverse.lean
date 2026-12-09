import Operational
import OperationalDecoderBound
import OperationalKL

/-! Information-theoretic converse for the finite coding model. -/

noncomputable section

namespace FeedbackGain.Operational

open scoped BigOperators

variable {S X Y : Type} [Fintype S] [Fintype Y]

theorem achievable_le_of_divergenceBound (W : StateChannel S X Y) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (C r : ℝ)
    (h : ∀ n (P : Policy S X Y n), (fb = false → P.noFeedback) →
      finiteKL (policyOutputMass W P) (iidMass q) ≤ n * C)
    (hr : Achievable W fb r) : r ≤ C := by
  apply rate_le_of_decoder_bound hr.1
  intro δ hδ
  obtain ⟨N, codes⟩ := hr.2 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hm, K, ha, hrn, he⟩ := codes n hn
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hb := decoder_success_log_le_div (fun m : Fin m => policyOutputMass W (K.policy m))
    (iidMass q) K.decode (fun m y => policyOutputMass_nonneg W (K.policy m) y)
    (fun m => policyOutputMass_sum W (K.policy m))
    (fun y => Finset.prod_pos fun _ _ => hq _) (iidMass_sum q n)
  have hmean : (∑ i : Fin m, finiteKL (policyOutputMass W (K.policy i)) (iidMass q)) /
      (m : ℝ) ≤ (n : ℝ) * C := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    calc
      _ ≤ ∑ _i : Fin m, (n : ℝ) * C := Finset.sum_le_sum fun i _ =>
        h n (K.policy i) fun hfb => ha hfb i
      _ = _ := by simp [mul_comm]
  have hb' : K.success W * Real.log m - Real.log 2 ≤
      (∑ i : Fin m, finiteKL (policyOutputMass W (K.policy i)) (iidMass q)) / (m : ℝ) := by
    simpa [finiteKL, Code.success] using hb
  have hs := hb'.trans hmean
  refine ⟨m, hm, hrn, K.error W, he, ?_⟩
  unfold Code.error
  linarith

theorem capacity_le_of_divergenceBound (W : StateChannel S X Y) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n (P : Policy S X Y n), (fb = false → P.noFeedback) →
      finiteKL (policyOutputMass W P) (iidMass q) ≤ n * C) :
    capacity W fb ≤ C := by
  apply Real.sSup_le _ hC
  intro r hr
  exact achievable_le_of_divergenceBound W fb q hq C r h hr

theorem blockKL_snoc {n : ℕ} (W : StateChannel S X Y) (hW : W.fullSupport)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (P : Policy S X Y (n+1)) :
    finiteKL (policyOutputMass W P) (iidMass q) =
      finiteKL (policyOutputMass W P.dropLast) (iidMass q) +
        ∑ y : Word Y n, policyOutputMass W P.dropLast y *
          finiteKL (nextOutputProb W P y) q.prob := by
  let r := policyOutputMass W P.dropLast
  let p := nextOutputProb W P
  have hprod : ∀ (y : Word Y n) (z : Y), r y * p y z =
      policyOutputMass W P (Fin.snoc y z) := by
    intro y z
    simp only [r, p, nextOutputProb]
    field_simp [(policyOutputMass_pos W hW P.dropLast y).ne']
  have hqprod (y : Word Y n) (z : Y) :
      iidMass q (Fin.snoc y z) = iidMass q y * q.prob z := by
    simp [iidMass, Fin.prod_univ_castSucc]
  have hc := finiteKL_chain r (iidMass q) p (fun _ => q.prob)
    (fun y => Finset.prod_pos fun _ _ => hq _) (fun _ z => hq z)
    (nextOutputProb_sum W hW P)
  unfold finiteKL at hc ⊢
  rw [sum_words_succ]
  simpa only [Fintype.sum_prod_type, hprod, hqprod] using hc

def expectedPotential {n : ℕ} (W : StateChannel S X Y) (P : Policy S X Y n)
    (φ : (S → ℝ) → ℝ) : ℝ :=
  ∑ y : Word Y n, policyOutputMass W P y * φ (frontBelief W P y)

theorem expectedPotential_snoc {n : ℕ} (W : StateChannel S X Y) (hW : W.fullSupport)
    (P : Policy S X Y (n+1)) (φ : (S → ℝ) → ℝ) :
    expectedPotential W P φ = ∑ y : Word Y n, policyOutputMass W P.dropLast y *
      ∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z)) := by
  rw [expectedPotential, sum_words_succ]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.mul_sum, nextOutputProb]
  apply Finset.sum_congr rfl
  intro z _
  field_simp [(policyOutputMass_pos W hW P.dropLast y).ne']

theorem blockPotentialBound (W : StateChannel S X Y) (hW : W.fullSupport) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (φ : (S → ℝ) → ℝ) (C : ℝ)
    (hstep : ∀ n (P : Policy S X Y (n+1)), (fb = false → P.noFeedback) → ∀ y,
      finiteKL (nextOutputProb W P y) q.prob +
          (∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z))) -
          φ (frontBelief W P.dropLast y) ≤ C)
    (n : ℕ) (P : Policy S X Y n) (hP : fb = false → P.noFeedback) :
    finiteKL (policyOutputMass W P) (iidMass q) + expectedPotential W P φ ≤
      n * C + φ W.prior.prob := by
  classical
  induction n with
  | zero =>
    letI : Unique (Word Y 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    have hout (y : Word Y 0) : policyOutputMass W P y = 1 := by
      simp [policyOutputMass, pathMass, iidMass_sum]
    simp [finiteKL, expectedPotential, hout, iidMass, frontBelief_zero]
  | succ n ih =>
    have hpre := ih P.dropLast (fun hfb => Policy.noFeedback_dropLast (hP hfb))
    have hstep' := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      mul_le_mul_of_nonneg_left (hstep n P hP y)
        (policyOutputMass_nonneg W P.dropLast y)
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, policyOutputMass_sum, one_mul] at hstep'
    rw [blockKL_snoc W hW q hq, expectedPotential_snoc W hW]
    rw [expectedPotential] at hpre
    push_cast
    linarith only [hpre, hstep']

theorem capacity_le_of_potential (W : StateChannel S X Y) (hW : W.fullSupport) (fb : Bool)
    (q : Distribution Y) (hq : ∀ y, 0 < q.prob y) (φ : (S → ℝ) → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hmin : ∀ p, (∀ s, 0 ≤ p s) → (∑ s, p s = 1) → φ W.prior.prob ≤ φ p)
    (hstep : ∀ n (P : Policy S X Y (n+1)), (fb = false → P.noFeedback) → ∀ y,
      finiteKL (nextOutputProb W P y) q.prob +
          (∑ z : Y, nextOutputProb W P y z * φ (frontBelief W P (Fin.snoc y z))) -
          φ (frontBelief W P.dropLast y) ≤ C) :
    capacity W fb ≤ C := by
  apply capacity_le_of_divergenceBound W fb q hq C hC
  intro n P hP
  have hb := blockPotentialBound W hW fb q hq φ C hstep n P hP
  have hE : φ W.prior.prob ≤ expectedPotential W P φ := by
    unfold expectedPotential
    calc
      _ = ∑ y : Word Y n, policyOutputMass W P y * φ W.prior.prob := by
        rw [← Finset.sum_mul, policyOutputMass_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hmin _ (frontBelief_nonneg W P y)
          (frontBelief_sum W hW P y)) (policyOutputMass_nonneg W P y)
  linarith

end FeedbackGain.Operational
