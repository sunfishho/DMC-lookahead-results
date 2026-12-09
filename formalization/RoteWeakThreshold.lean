import RoteComputable

/-! The same construction handles the weak cutpoint because its nonconstant
instances never meet the cutpoint exactly. -/

namespace Rote

open scoped Matrix

theorem score_ne_zero (v w : List Bool) : (initial ᵥ* wordMatrix v w) 0 ≠ 0 := by
  by_cases h : v = w
  · exact ne_of_gt ((score_pos_iff v w).mpr h)
  · have hs := separation v w h
    have h₀ := scale_pos v
    have h₁ : ((11/100 : ℚ) * scale v)^2 ≤ |value v-value w|^2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_abs] at h₁
    apply ne_of_lt
    rw [score]
    nlinarith [sq_pos_of_pos h₀]

theorem forced_prefix_ne_zero (s : Domino) (tiles : Fin 4 → Domino) (w : List (Fin 4)) :
    (w.foldl (fun st i => splitStep (dominoColumn tiles) (dominoTail tiles) i st)
      (forcedStart s)).1 ≠ 0 := by
  have h : (initial ᵥ* ((s :: w.map tiles).map dominoMatrix).prod) 0 ≠ 0 := by
    rw [domino_product]
    exact score_ne_zero _ _
  rw [forcedStart, forced_fold_eq]
  simpa only [splitVector, Matrix.vecMul_vecMul, List.map_cons, List.prod_cons, List.map_map] using h

theorem assembled_score_ne_zero (p : RestrictedPCP.Instance) (w : List Bool) :
    run (assembledMatrices p.2) w (binaryStart (forcedStart p.1)) 0 ≠ 0 := by
  unfold assembledMatrices
  rw [run_transpose, binaryStart, binaryPack_mul_product, binaryPack_zero, binary_run_score]
  exact forced_prefix_ne_zero p.1 p.2 _

theorem pad_eq_cutpoint (A : Bool → Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ)
    (w : List Bool) (i : Fin n) :
    run (padMatrix A) w (padStart x) (Fin.castAdd 2 i) = 1 / ((n+2 : ℕ) : ℚ) ↔
      run A w x i = 0 := by
  have hm : 0 ≤ padMatrixBound A := by
    exact Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : 0 ≤ padVectorBound x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hp : 0 < (padShrink n (padMatrixBound A))^w.length * padShrink n (padVectorBound x) :=
    mul_pos (pow_pos (padShrink_pos n hm) _) (padShrink_pos n hv)
  change run (shiftMatrix (padShrink n (padMatrixBound A)) ∘ (padLinear ∘ A)) w
      (shiftVector (padShrink n (padVectorBound x)) (padEmbed x)) (Fin.castAdd 2 i) = _ ↔ _
  rw [shift_run (by omega) _ _ (padLinear ∘ A) (fun b => padLinear_rows (A b))
    (fun b => padLinear_cols (A b)) w (padEmbed x) (padEmbed_mass x), padLinear_run]
  simp only [shiftVector, padEmbed_old, add_eq_left, mul_eq_zero, hp.ne', false_or]

theorem assembled_ne_cutpoint (p : RestrictedPCP.Instance) (w : List (Fin 2)) :
    run (assembled p).1 w (assembled p).2 0 ≠ 1/18 := by
  change run (padMatrix (assembledMatrices p.2) ∘ letterBit) w
      (padStart (binaryStart (forcedStart p.1))) 0 ≠ 1/18
  rw [run_map]
  intro h
  apply assembled_score_ne_zero p (w.map letterBit)
  exact (pad_eq_cutpoint _ _ _ (0 : Fin 16)).mp h

def PFAAcceptsWeak (p : PFA18) : Prop :=
  ∃ w : List (Fin 2), w ≠ [] ∧ 1/18 ≤ run p.1 w p.2 0

theorem fromRestrictedPCP_weak_iff (p : RestrictedPCP.Instance) :
    PFAAcceptsWeak (fromRestrictedPCP p) ↔ PFAAccepts (fromRestrictedPCP p) := by
  refine ⟨?_, fun ⟨w, hw, hp⟩ => ⟨w, hw, hp.le⟩⟩
  unfold fromRestrictedPCP
  split
  · exact fun _ => constantYes_accepts
  · rintro ⟨w, hw, hp⟩
    exact ⟨w, hw, lt_of_le_of_ne hp (Ne.symm (assembled_ne_cutpoint p w))⟩

theorem undecidable_PFA18_weak_of_restrictedPCP (hard : ¬ ComputablePred RestrictedPCP.Solvable) :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ PFAAcceptsWeak p)) → False := by
  intro decide hdec correct
  apply hard
  have h : Computable (fun p => decide (fromRestrictedPCP p)) :=
    hdec.comp prim_fromRestrictedPCP.to_comp
  exact ComputablePred.computable_iff.2 ⟨_, h, funext fun p => propext
    ((correct _ (fromRestrictedPCP_valid p)).trans
      ((fromRestrictedPCP_weak_iff p).trans (fromRestrictedPCP_correct p).symm)).symm⟩

def PFAAcceptsAny (p : PFA18) : Prop :=
  ∃ w : List (Fin 2), 1/18 < run p.1 w p.2 0

def PFAAcceptsWeakAny (p : PFA18) : Prop :=
  ∃ w : List (Fin 2), 1/18 ≤ run p.1 w p.2 0

theorem assembled_empty_lt_cutpoint (p : RestrictedPCP.Instance) (hs : p.1.1 ≠ p.1.2) :
    run (assembled p).1 [] (assembled p).2 0 < 1/18 := by
  apply lt_of_le_of_ne _ (assembled_ne_cutpoint p [])
  apply le_of_not_gt
  intro h
  apply (not_lt_of_ge (forcedStart_nonpos p.1 hs))
  simpa [binaryStart, embedPhase] using (assembled_word p []).mp h

theorem fromRestrictedPCP_any_iff (p : RestrictedPCP.Instance) :
    PFAAcceptsAny (fromRestrictedPCP p) ↔ PFAAccepts (fromRestrictedPCP p) := by
  refine ⟨?_, fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
  unfold fromRestrictedPCP
  split
  · exact fun _ => constantYes_accepts
  · rename_i hs
    rintro ⟨w, hw⟩
    refine ⟨w, ?_, hw⟩
    rintro rfl
    exact (not_lt_of_ge (assembled_empty_lt_cutpoint p hs).le) hw

theorem fromRestrictedPCP_weakAny_iff (p : RestrictedPCP.Instance) :
    PFAAcceptsWeakAny (fromRestrictedPCP p) ↔ PFAAccepts (fromRestrictedPCP p) := by
  refine ⟨?_, fun ⟨w, _, hw⟩ => ⟨w, hw.le⟩⟩
  unfold fromRestrictedPCP
  split
  · exact fun _ => constantYes_accepts
  · rename_i hs
    rintro ⟨w, hw⟩
    refine ⟨w, ?_, lt_of_le_of_ne hw (Ne.symm (assembled_ne_cutpoint p w))⟩
    rintro rfl
    exact (not_le_of_gt (assembled_empty_lt_cutpoint p hs)) hw

theorem undecidable_PFA18_variant (hard : ¬ ComputablePred RestrictedPCP.Solvable)
    (accept : PFA18 → Prop) (hc : ∀ p, accept (fromRestrictedPCP p) ↔ PFAAccepts (fromRestrictedPCP p)) :
    ∀ decide : PFA18 → Bool, Computable decide →
      (∀ p, PFAValid p → (decide p = true ↔ accept p)) → False := by
  intro decide hdec correct
  apply hard
  have h : Computable (fun p => decide (fromRestrictedPCP p)) :=
    hdec.comp prim_fromRestrictedPCP.to_comp
  exact ComputablePred.computable_iff.2 ⟨_, h, funext fun p => propext
    ((correct _ (fromRestrictedPCP_valid p)).trans
      ((hc p).trans (fromRestrictedPCP_correct p).symm)).symm⟩

end Rote
