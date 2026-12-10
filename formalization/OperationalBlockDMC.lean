import OperationalBlocks
import OperationalDMC

/-! Coding over a family of closed policies. Repeating closed policies
gives a memoryless channel whose outputs are entire blocks. -/

namespace FeedbackGain.Operational

open scoped BigOperators Classical

noncomputable section

variable {S X Y A : Type} [Fintype S] [Fintype Y] [Fintype A]

def blockWords (α : Type) (n : ℕ) : (k : ℕ) → Word (Word α n) k ≃ Word α (n*k)
  | 0 => by simpa only [Nat.mul_zero] using
      (Equiv.ofUnique (Word (Word α n) 0) (Word α 0))
  | k+1 =>
    (Fin.snocEquiv (fun _ : Fin (k+1) => Word α n)).symm.trans
      ((Equiv.prodComm _ _).trans (((blockWords α n k).prodCongr (Equiv.refl _)).trans
        (Fin.appendEquiv (n*k) n)))

theorem blockWords_succ {α : Type} {n k : ℕ} (x : Word (Word α n) (k+1)) :
    blockWords α n (k+1) x =
      Fin.append (blockWords α n k (fun i => x i.castSucc)) (x (Fin.last k)) := rfl

def blockPolicy {n : ℕ} (P : A → Policy S X Y n) :
    {k : ℕ} → Word A k → Policy S X Y (n*k)
  | 0, _ => ⟨fun i => i.elim0⟩
  | k+1, e => (blockPolicy P (fun i => e i.castSucc)).concat (P (e (Fin.last k)))

omit [Fintype S] [Fintype Y] [Fintype A] in
theorem blockPolicy_closed {n k : ℕ} (P : A → Policy S X Y n)
    (hP : ∀ a, (P a).closed) (e : Word A k) : (blockPolicy P e).closed := by
  induction k with
  | zero => intro i; exact i.elim0
  | succ k ih => exact Policy.closed_concat _ _ (ih _) (hP _)

omit [Fintype S] [Fintype Y] [Fintype A] in
theorem blockPolicy_noFeedback {n k : ℕ} (P : A → Policy S X Y n)
    (hP : ∀ a, (P a).noFeedback) (e : Word A k) : (blockPolicy P e).noFeedback := by
  induction k with
  | zero => intro i; exact i.elim0
  | succ k ih => exact Policy.noFeedback_concat _ _ (ih _) (hP _)

def blockKernel {n : ℕ} (W : StateChannel S X Y) (P : A → Policy S X Y n)
    (a : A) : Word Y n → ℝ :=
  policyOutputMass W (P a)

omit [Fintype A] in
theorem blockPolicy_output {n k : ℕ} (W : StateChannel S X Y) (z : S)
    (P : A → Policy S X Y n) (hP : ∀ a, (P a).closed)
    (e : Word A k) (y : Word (Word Y n) k) :
    policyOutputMass W (blockPolicy P e) (blockWords Y n k y) =
      DMC.wordKernel (blockKernel W P) e y := by
  induction k with
  | zero =>
    letI : Unique (Word Y (n * 0)) := by
      simpa only [Nat.mul_zero] using (inferInstance : Unique (Word Y 0))
    have hmass := policyOutputMass_sum W (blockPolicy P e)
    rw [Subsingleton.elim (blockWords Y n 0 y) default]
    simpa [DMC.wordKernel, Finset.univ_unique] using hmass
  | succ k ih =>
    rw [blockWords_succ, blockPolicy, policyOutputMass_concat W _ _ (blockPolicy_closed P hP _) z,
      ih]
    simp only [DMC.wordKernel, Fin.prod_univ_castSucc, blockKernel]

def blockCode {n k M : ℕ} (P : A → Policy S X Y n)
    (e : Fin M → Word A k) (d : Word (Word Y n) k → Fin M) :
    Code S X Y (n*k) M :=
  ⟨fun m => blockPolicy P (e m), fun y => d ((blockWords Y n k).symm y)⟩

omit [Fintype S] [Fintype Y] [Fintype A] in
theorem blockCode_allowed {n k M : ℕ} (P : A → Policy S X Y n) (fb : Bool)
    (hP : fb = false → ∀ a, (P a).noFeedback)
    (e : Fin M → Word A k) (d : Word (Word Y n) k → Fin M) :
    (blockCode P e d).allowed fb := by
  intro h m
  exact blockPolicy_noFeedback P (hP h) (e m)

theorem blockCode_error {n k M : ℕ} (hM : 0 < M)
    (W : StateChannel S X Y) (z : S)
    (P : A → Policy S X Y n) (hP : ∀ a, (P a).closed)
    (e : Fin M → Word A k) (d : Word (Word Y n) k → Fin M) :
    (blockCode P e d).error W = DMC.averageError (blockKernel W P) e d := by
  classical
  have hs :
      (blockCode P e d).success W =
        (∑ y, DMC.wordKernel (blockKernel W P) (e (d y)) y) / (M : ℝ) := by
    unfold Code.success
    rw [← Equiv.sum_comp (blockWords Y n k)]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    simp only [blockCode, Equiv.symm_apply_apply]
    exact blockPolicy_output W z P hP (e (d y)) y
  have hm (m : Fin M) :
      ∑ y, DMC.wordKernel (blockKernel W P) (e m) y = 1 :=
    DMC.sum_wordKernel _ (fun a => policyOutputMass_sum W (P a)) _
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold Code.error DMC.averageError
  rw [hs]
  have hcomplement (m : Fin M) (y : Word (Word Y n) k) :
      DMC.wordKernel (blockKernel W P) (e m) y * DMC.indicator (d y ≠ m) =
        DMC.wordKernel (blockKernel W P) (e m) y -
          (if m = d y then DMC.wordKernel (blockKernel W P) (e m) y else 0) := by
    by_cases h : m = d y <;> simp [h, Ne.symm, DMC.indicator]
  simp only [hcomplement, Finset.sum_sub_distrib, hm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

def Code.pad {n M : ℕ} (C : Code S X Y n M) (x : X) (k : ℕ) :
    Code S X Y (n+k) M :=
  ⟨fun m => (C.policy m).concat (Policy.constant x k),
    fun y => C.decode (takeWord (Nat.le_add_right n k) y)⟩

omit [Fintype S] [Fintype Y] in
theorem Code.pad_allowed {n M : ℕ} (C : Code S X Y n M) (x : X) (k : ℕ) (fb : Bool)
    (hC : C.allowed fb) : (C.pad x k).allowed fb := by
  intro h m
  exact Policy.noFeedback_concat _ _ (hC h m) (Policy.constant_noFeedback x k)

theorem Code.pad_error {n M : ℕ} (C : Code S X Y n M) (W : StateChannel S X Y) (z : S)
    (hC : ∀ m, (C.policy m).closed) (x : X) (k : ℕ) :
    (C.pad x k).error W = C.error W := by
  unfold Code.error Code.success
  congr 2
  rw [sum_words_add]
  simp only [Code.pad]
  have ht (y : Word Y n) (v : Word Y k) :
      takeWord (Nat.le_add_right n k) (Fin.append y v) = y := by
    funext i
    exact Fin.append_left y v i
  simp_rw [ht, policyOutputMass_concat W _ _ (hC _) z, ← Finset.mul_sum,
    policyOutputMass_sum, mul_one]

theorem achievable_of_closed_kernel_of_pos {n : ℕ}
    (W : StateChannel S X Y) (z : S) (dummy : X)
    (P : A → Policy S X Y n) (hP : ∀ a, (P a).closed)
    (hKpos : ∀ a y, 0 < blockKernel W P a y)
    (fb : Bool) (hfb : fb = false → ∀ a, (P a).noFeedback)
    (hn : 0 < n) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr : r * (n : ℝ) < DMC.information p (blockKernel W P)) :
    Achievable W fb r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let R := (r * (n : ℝ) + DMC.information p (blockKernel W P))/2
  have hR : R < DMC.information p (blockKernel W P) := by dsimp [R]; linarith
  have hRr : r * (n : ℝ) < R := by dsimp [R]; linarith
  have hR₀ : 0 ≤ R := (mul_nonneg hr₀ hn'.le).trans hRr.le
  refine ⟨hr₀, fun δ hδ => ?_⟩
  obtain ⟨K,hK⟩ := DMC.strict_rate_achievable p (blockKernel W P) hp hp₁
    hKpos (fun a => policyOutputMass_sum W (P a))
    hR₀ hR δ hδ
  obtain ⟨K',hK'⟩ := exists_nat_gt (r * (n : ℝ) / (R-r*n))
  let N := n * max K (max K' 1)
  refine ⟨N, fun t ht => ?_⟩
  let k := t / n
  let j := t % n
  have hkt : n*k+j = t := Nat.div_add_mod t n
  have hk : max K (max K' 1) ≤ k := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    simpa [N, mul_comm] using ht
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hkK' : K' ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₁ : 1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₁
  have hj : j < n := Nat.mod_lt _ hn
  have hj' : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
  obtain ⟨M,e,d,hM,hRate,he⟩ := hK k hkK
  have hmargin : r * (n : ℝ) ≤ (R-r*n)*(k : ℝ) := by
    have hK'k : (K' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK'
    have H := (div_lt_iff₀ (sub_pos.mpr hRr)).mp (hK'.trans_le hK'k)
    linarith
  have hsize : r*(t : ℝ) ≤ R*(k : ℝ) := by
    rw [← hkt, Nat.cast_add, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left hj'.le hr₀]
  let C := blockCode P e d
  let D := C.pad dummy j
  have hAllow : D.allowed fb := Code.pad_allowed C dummy j fb (blockCode_allowed P fb hfb e d)
  have hErr : D.error W ≤ δ := by
    rw [Code.pad_error C W z (fun m => blockPolicy_closed P hP (e m))]
    rwa [blockCode_error hM W z P hP e d]
  have hRfinal := hsize.trans ((le_div_iff₀ hk').mp hRate)
  rw [← hkt]
  exact ⟨M,hM,D,hAllow,by rwa [hkt],hErr⟩

theorem achievable_of_closed_kernel {n : ℕ}
    (W : StateChannel S X Y) (hW : W.fullSupport) (z : S) (dummy : X)
    (P : A → Policy S X Y n) (hP : ∀ a, (P a).closed)
    (fb : Bool) (hfb : fb = false → ∀ a, (P a).noFeedback)
    (hn : 0 < n) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr : r * (n : ℝ) < DMC.information p (blockKernel W P)) :
    Achievable W fb r :=
  achievable_of_closed_kernel_of_pos W z dummy P hP
    (fun a y => policyOutputMass_pos W hW (P a) y) fb hfb hn p hp hp₁ r hr₀ hr

end

end FeedbackGain.Operational
