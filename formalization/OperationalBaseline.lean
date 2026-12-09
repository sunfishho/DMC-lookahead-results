import OperationalBlockDMC

/-! Baseline schedules of two state-independent inputs and the operational
capacity lower bound from their equal-weight prior. -/

namespace FeedbackGain.Operational

open scoped BigOperators Classical

noncomputable section

variable {S X Y : Type} [Fintype S] [Fintype Y]

def Policy.schedule {n : ℕ} (f : Word X n) : Policy S X Y n :=
  ⟨fun i _ _ => f i⟩

omit [Fintype S] [Fintype Y] in
theorem Policy.schedule_closed {n : ℕ} (f : Word X n) :
    (Policy.schedule (S := S) (Y := Y) f).closed := fun _ _ _ _ _ => rfl

omit [Fintype S] [Fintype Y] in
theorem Policy.schedule_noFeedback {n : ℕ} (f : Word X n) :
    (Policy.schedule (S := S) (Y := Y) f).noFeedback := fun _ _ _ _ => rfl

def halfPrior (_ : Bool) : ℝ := 1/2

theorem halfPrior_nonneg (b : Bool) : 0 ≤ halfPrior b := by norm_num [halfPrior]

theorem halfPrior_sum : ∑ b, halfPrior b = 1 := by norm_num [Fintype.sum_bool, halfPrior]

def baselinePolicies (inputs : Bool → X) {n : ℕ} (b : Word Bool n) : Policy S X Y n :=
  Policy.schedule (inputs ∘ b)

omit [Fintype S] [Fintype Y] in
theorem baselinePolicies_closed (inputs : Bool → X) {n : ℕ} (b : Word Bool n) :
    (baselinePolicies (S := S) (Y := Y) inputs b).closed :=
  Policy.schedule_closed _

omit [Fintype S] [Fintype Y] in
theorem baselinePolicies_noFeedback (inputs : Bool → X) {n : ℕ} (b : Word Bool n) :
    (baselinePolicies (S := S) (Y := Y) inputs b).noFeedback :=
  Policy.schedule_noFeedback _

theorem baselinePolicies_output (W : StateChannel S X Y) (inputs : Bool → X)
    (K : Bool → Y → ℝ) (hK : ∀ b s y, (W.row (inputs b) s).prob y = K b y)
    {n : ℕ} (b : Word Bool n) (y : Word Y n) :
    policyOutputMass W (baselinePolicies inputs b) y = DMC.wordKernel K b y := by
  simp only [policyOutputMass, policyStepLaw, pathMass, baselinePolicies,
    Policy.schedule, Function.comp_apply, hK, DMC.wordKernel, ← Finset.sum_mul,
    iidMass_sum, one_mul]

theorem baselinePolicies_mean (W : StateChannel S X Y) (inputs : Bool → X)
    (K : Bool → Y → ℝ) (hK : ∀ b s y, (W.row (inputs b) s).prob y = K b y)
    (q : Y → ℝ) (hq : DMC.outputMass halfPrior K = q) {n : ℕ} (y : Word Y n) :
    ∑ b : Word Bool n, DMC.productMass halfPrior b *
      policyOutputMass W (baselinePolicies inputs b) y = DMC.productMass q y := by
  rw [← hq, ← DMC.word_output_mass]
  simp [baselinePolicies_output W inputs K hK]

theorem baselinePolicies_divergence (W : StateChannel S X Y) (inputs : Bool → X)
    (K : Bool → Y → ℝ) (hK : ∀ b s y, (W.row (inputs b) s).prob y = K b y)
    (hKpos : ∀ b y, 0 < K b y) (hK₁ : ∀ b, ∑ y, K b y = 1)
    (q : Y → ℝ) (hq : ∀ y, 0 < q y) (C : ℝ) (hC : ∀ b, DMC.divergence (K b) q = C)
    {n : ℕ} (b : Word Bool n) :
    DMC.divergence (policyOutputMass W (baselinePolicies inputs b)) (DMC.productMass q) =
      (n : ℝ) * C := by
  rw [show policyOutputMass W (baselinePolicies inputs b) = DMC.wordKernel K b from
    funext (baselinePolicies_output W inputs K hK b), DMC.divergence_wordKernel K q hq hKpos hK₁]
  simp [hC, nsmul_eq_mul]

theorem achievable_zero (W : StateChannel S X Y) (x : X) (fb : Bool) :
    Achievable W fb 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  let C : Code S X Y n 1 := ⟨fun _ => Policy.constant x n, fun _ => 0⟩
  refine ⟨1, Nat.one_pos, C, (fun _ _ => Policy.constant_noFeedback x n), ?_, ?_⟩
  · simp
  · simp [Code.error, Code.success, C, policyOutputMass_sum, hε.le]

theorem achievable_rates_bddAbove [Nonempty Y] (W : StateChannel S X Y) (fb : Bool) :
    BddAbove {r | Achievable W fb r} := by
  have hc₀ : 0 < (Fintype.card Y : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Y)
  refine ⟨Real.log 2 + Real.log (Fintype.card Y : ℝ), fun r hr => ?_⟩
  obtain ⟨N,hN⟩ := hr.2 (1/2) (by norm_num)
  let n := max N 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  obtain ⟨M,hM,C,_,hRate,hErr⟩ := hN n (le_max_left _ _)
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsuccess : (M : ℝ) / 2 ≤ ∑ y, policyOutputMass W (C.policy (C.decode y)) y := by
    have h := (le_div_iff₀ hMR).mp (show 1/2 ≤ C.success W by
      dsimp [Code.error] at hErr
      linarith)
    linarith
  have hcard :
      (∑ y, policyOutputMass W (C.policy (C.decode y)) y) ≤ (Fintype.card Y : ℝ)^n := by
    classical
    calc
      _ ≤ ∑ _ : Word Y n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← policyOutputMass_sum W (C.policy (C.decode y))]
        exact Finset.single_le_sum (fun z _ => policyOutputMass_nonneg W _ z) (Finset.mem_univ y)
      _ = _ := by simp [nsmul_eq_mul]
  have hM₂ : (M : ℝ) ≤ 2 * (Fintype.card Y : ℝ)^n := by linarith [hsuccess.trans hcard]
  have hlogs := Real.log_le_log hMR hM₂
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hc₀.ne'), Real.log_pow] at hlogs
  change r ≤ Real.log 2 + Real.log (Fintype.card Y : ℝ)
  by_contra! h
  have hg := mul_lt_mul_of_pos_right h hn₀
  nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num),
    mul_nonneg (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le (sub_nonneg.mpr hn)]

theorem capacity_lower_of_lt [Nonempty Y] (W : StateChannel S X Y) (x : X) (fb : Bool) (C : ℝ)
    (h : ∀ r, 0 ≤ r → r < C → Achievable W fb r) : C ≤ capacity W fb := by
  have hbd := achievable_rates_bddAbove W fb
  have hz : 0 ≤ capacity W fb := le_csSup hbd (achievable_zero W x fb)
  by_contra! hb
  let r := (C + capacity W fb)/2
  have hr₀ : 0 ≤ r := by dsimp [r]; linarith
  have hrc : r < C := by dsimp [r]; linarith
  have hh : r ≤ capacity W fb := le_csSup hbd (h r hr₀ hrc)
  dsimp [r] at hh
  linarith

theorem capacity_mono_feedback [Nonempty Y] (W : StateChannel S X Y) (x : X) :
    capacity W false ≤ capacity W true := by
  apply csSup_le
  · exact ⟨0, achievable_zero W x false⟩
  · intro r hr
    apply le_csSup (achievable_rates_bddAbove W true)
    refine ⟨hr.1, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hr.2 ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨M, hM, C, _, hR, hE⟩ := hN n hn
    exact ⟨M, hM, C, (fun h => Bool.noConfusion h), hR, hE⟩

theorem baseline_le_capacity [Nonempty Y] (W : StateChannel S X Y) (hW : W.fullSupport)
    (z : S) (dummy : X) (inputs : Bool → X) (fb : Bool)
    (K : Bool → Y → ℝ) (hK : ∀ b s y, (W.row (inputs b) s).prob y = K b y)
    (q : Y → ℝ) (hq : ∀ y, 0 < q y) (hq₁ : DMC.outputMass halfPrior K = q)
    (C : ℝ) (hC : ∀ b, DMC.divergence (K b) q = C) : C ≤ capacity W fb := by
  apply capacity_lower_of_lt W dummy fb
  intro r hr hrc
  let P : Bool → Policy S X Y 1 := fun b => Policy.constant (inputs b) 1
  apply achievable_of_closed_kernel W hW z dummy P
    (fun b => Policy.constant_closed (inputs b) 1) fb
    (fun _ b => Policy.constant_noFeedback (inputs b) 1) Nat.one_pos
    halfPrior halfPrior_nonneg halfPrior_sum r hr
  have hP_o (b : Bool) (y : Word Y 1) : blockKernel W P b y = K b (y 0) := by
    change policyOutputMass W (baselinePolicies inputs (fun (_ : Fin 1) => b)) y = _
    simp [baselinePolicies_output W inputs K hK, DMC.wordKernel]
  have hPpos (b : Bool) (y : Word Y 1) : 0 < blockKernel W P b y :=
    policyOutputMass_pos W hW _ _
  let q' : Word Y 1 → ℝ := fun y => q (y 0)
  have href : DMC.outputMass halfPrior (blockKernel W P) = q' := by
    funext y
    simp only [DMC.outputMass, hP_o]
    exact congrFun hq₁ (y 0)
  have hdiv (b : Bool) : DMC.divergence (blockKernel W P b) q' = C := by
    unfold DMC.divergence
    simp only [hP_o, q']
    let ev : Word Y 1 ≃ Y := Equiv.funUnique (Fin 1) Y
    exact (Equiv.sum_comp ev (fun y => K b y * Real.log (K b y / q y))).trans (hC b)
  rw [DMC.information_eq_mean_divergence _ _ halfPrior_nonneg halfPrior_sum hPpos
    q' (fun y => hq (y 0)), href]
  have hmean : (∑ b, halfPrior b * DMC.divergence (blockKernel W P b) q') = C := by
    simp only [hdiv, ← Finset.sum_mul, halfPrior_sum, one_mul]
  have hzero : DMC.divergence q' q' = 0 := by
    simp [DMC.divergence, q', fun y : Word Y 1 => (hq (y 0)).ne']
  rw [hmean, hzero, sub_zero]
  simpa using hrc

end

end FeedbackGain.Operational
