import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Finite KL divergence and the quantitative bounds used for the channel. -/

namespace FeedbackGain

open scoped BigOperators

/-- Relative entropy in bits. -/
noncomputable def relEntropy {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ i, P i * Real.log (P i / Q i) / Real.log 2

private theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private theorem log_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private theorem one_half_le_log_two : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 by norm_num)
  norm_num at h
  linarith

theorem relEntropy_sub {α : Type*} [Fintype α] {P R Q : α → ℝ}
    (hP : ∀ i, 0 < P i) (hR : ∀ i, 0 < R i) (hQ : ∀ i, 0 < Q i) :
    relEntropy P Q - relEntropy R Q =
      relEntropy P R + ∑ i, (P i - R i) * Real.log (R i / Q i) / Real.log 2 := by
  unfold relEntropy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.log_div (hP i).ne' (hQ i).ne', Real.log_div (hR i).ne' (hQ i).ne',
    Real.log_div (hP i).ne' (hR i).ne']
  ring

theorem relEntropy_le_chiSq {α : Type*} [Fintype α] {P R : α → ℝ}
    (hP : ∀ i, 0 < P i) (hR : ∀ i, 0 < R i)
    (hPSum : ∑ i, P i = 1) (hRSum : ∑ i, R i = 1) :
    relEntropy P R ≤ ∑ i, (P i - R i)^2 / R i / Real.log 2 := by
  have hb (i : α) : P i * Real.log (P i / R i) / Real.log 2 ≤
      (P i - R i)^2 / R i / Real.log 2 + (P i - R i) / Real.log 2 := by
    calc
      _ ≤ P i * (P i / R i - 1) / Real.log 2 :=
        (div_le_div_iff_of_pos_right log_two_pos).2
          (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hP i) (hR i)))
            (hP i).le)
      _ = _ := by field_simp [(hR i).ne']; ring
  unfold relEntropy
  calc
    _ ≤ ∑ i, ((P i - R i)^2 / R i / Real.log 2 + (P i - R i) / Real.log 2) :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        hPSum, hRSum, sub_self, zero_div, add_zero]

theorem relEntropy_nonneg {α : Type*} [Fintype α] {P R : α → ℝ}
    (hP : ∀ i, 0 < P i) (hR : ∀ i, 0 < R i)
    (hPSum : ∑ i, P i = 1) (hRSum : ∑ i, R i = 1) :
    0 ≤ relEntropy P R := by
  have hb (i : α) : (P i - R i) / Real.log 2 ≤
      P i * Real.log (P i / R i) / Real.log 2 := by
    refine (div_le_div_iff_of_pos_right log_two_pos).2 ?_
    have hl := Real.log_le_sub_one_of_pos (div_pos (hR i) (hP i))
    rw [Real.log_div (hR i).ne' (hP i).ne'] at hl
    rw [Real.log_div (hP i).ne' (hR i).ne']
    have hm := mul_le_mul_of_nonneg_left hl (hP i).le
    have hmul : P i * (R i / P i - 1) = R i - P i := by
      rw [mul_sub, mul_div_cancel₀ _ (hP i).ne', mul_one]
    rw [hmul] at hm
    linarith
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hb i)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hPSum, hRSum, sub_self, zero_div] at h
  exact h

/-- A Hellinger lower bound, stated in bits with a conservative constant. -/
theorem hellingerSq_le_relEntropy {α : Type*} [Fintype α] {P R : α → ℝ}
    (hP : ∀ i, 0 < P i) (hR : ∀ i, 0 < R i)
    (hPSum : ∑ i, P i = 1) (hRSum : ∑ i, R i = 1) :
    (∑ i, (Real.sqrt (P i) - Real.sqrt (R i))^2) ≤ relEntropy P R := by
  have hterm (i : α) :
      (Real.sqrt (P i) - Real.sqrt (R i))^2 + (P i - R i) ≤
        P i * Real.log (P i / R i) := by
    let a := Real.sqrt (P i)
    let b := Real.sqrt (R i)
    have ha : 0 < a := Real.sqrt_pos.2 (hP i)
    have hb : 0 < b := Real.sqrt_pos.2 (hR i)
    have ha2 : a^2 = P i := Real.sq_sqrt (hP i).le
    have hb2 : b^2 = R i := Real.sq_sqrt (hR i).le
    have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have hs := mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hP i).le)
    have hlog : Real.log (b / a) = -Real.log (P i / R i) / 2 := by
      rw [Real.log_div hb.ne' ha.ne']
      dsimp [a, b]
      rw [Real.log_sqrt (hP i).le, Real.log_sqrt (hR i).le,
        Real.log_div (hP i).ne' (hR i).ne']
      ring
    rw [hlog] at hs
    have hright : 2 * P i * (b / a - 1) = 2*a*b - 2*P i := by
      rw [← ha2]
      field_simp [ha.ne']
    rw [hright] at hs
    change (a-b)^2 + (P i - R i) ≤ _
    nlinarith only [hs, ha2, hb2]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hPSum, hRSum, sub_self, add_zero] at hs
  unfold relEntropy
  rw [← Finset.sum_div]
  refine hs.trans ?_
  have hn := le_trans (Finset.sum_nonneg (fun i _ => sq_nonneg (Real.sqrt (P i) - Real.sqrt (R i)))) hs
  apply (le_div_iff₀ log_two_pos).2
  nlinarith only [mul_le_mul_of_nonneg_left log_two_le_one hn]

/-- A quadratic lower bound on relative entropy in terms of the finite ℓ¹ distance. -/
theorem l1Sq_le_four_relEntropy {α : Type*} [Fintype α] {P R : α → ℝ}
    (hP : ∀ i, 0 < P i) (hR : ∀ i, 0 < R i)
    (hPSum : ∑ i, P i = 1) (hRSum : ∑ i, R i = 1) :
    (∑ i, |P i - R i|)^2 ≤ 4 * relEntropy P R := by
  let a : α → ℝ := fun i => |Real.sqrt (P i) - Real.sqrt (R i)|
  let b : α → ℝ := fun i => Real.sqrt (P i) + Real.sqrt (R i)
  have hab (i) : |P i - R i| = a i * b i := by
    unfold a b
    have hz : (Real.sqrt (P i) - Real.sqrt (R i)) *
        (Real.sqrt (P i) + Real.sqrt (R i)) = P i - R i := by
      nlinarith only [Real.sq_sqrt (hP i).le, Real.sq_sqrt (hR i).le]
    rw [← hz, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt (P i) + Real.sqrt (R i))]
  simp only [hab]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b).trans ?_
  have ha : (∑ i, (a i)^2) ≤ relEntropy P R := by
    simpa [a, sq_abs] using hellingerSq_le_relEntropy hP hR hPSum hRSum
  have hb (i) : (b i)^2 ≤ 2 * P i + 2 * R i := by
    unfold b
    nlinarith only [Real.sq_sqrt (hP i).le, Real.sq_sqrt (hR i).le,
      sq_nonneg (Real.sqrt (P i) - Real.sqrt (R i))]
  have hbs : (∑ i, (b i)^2) ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * P i + 2 * R i) := Finset.sum_le_sum (fun i _ => hb i)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hPSum, hRSum]; norm_num
  rw [mul_comm (4 : ℝ)]
  exact mul_le_mul ha hbs (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (relEntropy_nonneg hP hR hPSum hRSum)

/-- Strong convexity of `x log x` for positive ratios at most two. -/
theorem convexOn_mulLog_sub_quarter_sq :
    ConvexOn ℝ (Set.Icc (1/3 : ℝ) 2) (fun x => x * Real.log x - x^2/4) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => Real.log x + 1 - x/2)
    (f'' := fun x => x⁻¹ - 1/2) (convex_Icc _ _) ?_ ?_ ?_ ?_
  · exact (Real.continuous_mul_log.sub ((continuous_id.pow 2).div_const 4)).continuousOn
  · intro x hx
    have hxl : 1/3 ≤ x := (interior_subset hx).1
    have hx₀ : x ≠ 0 := by linarith
    have hd := (Real.hasDerivAt_mul_log hx₀).sub (((hasDerivAt_id x).pow 2).div_const 4)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq]
    ring
  · intro x hx
    have hxl : 1/3 ≤ x := (interior_subset hx).1
    have hx₀ : x ≠ 0 := by linarith
    have hd := ((Real.hasDerivAt_log hx₀).add_const 1).sub ((hasDerivAt_id x).div_const 2)
    convert hd.hasDerivWithinAt using 1 <;> rfl
  · intro x hx
    have hx' : x ∈ Set.Icc (1/3 : ℝ) 2 := interior_subset hx
    have hx₀ : 0 < x := by linarith [hx'.1]
    apply sub_nonneg.mpr
    rw [inv_eq_one_div, le_div_iff₀ hx₀]
    linarith [hx'.2]

/-- Jensen's inequality with a quarter of the weighted variance as a lower bound
on the deficit for the likelihood-ratio function. -/
theorem mulLog_mixture_gap {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (1/3 : ℝ) 2) :
    (∑ i, w i * x i) * Real.log (∑ i, w i * x i) +
        (∑ i, w i * (x i - (∑ j, w j * x j))^2) / 4 ≤
      ∑ i, w i * (x i * Real.log (x i)) := by
  let m := ∑ i, w i * x i
  change m * Real.log m + (∑ i, w i * (x i - m)^2) / 4 ≤ _
  have h := convexOn_mulLog_sub_quarter_sq.map_sum_le
    (t := Finset.univ) (w := w) (p := x) (fun i _ => hw i) hws (fun i _ => hx i)
  simp only [smul_eq_mul] at h
  change m * Real.log m - m^2/4 ≤ _ at h
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div] at h
  have hvar : (∑ i, w i * (x i - m)^2) = (∑ i, w i * (x i)^2) - m^2 := by
    have hid (i : ι) : w i * (x i - m)^2 =
        w i * (x i)^2 - (2*m) * (w i * x i) + w i * m^2 := by ring
    simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hws, one_mul]
    change (∑ i, w i * (x i)^2) - (2*m)*m + m^2 = _
    ring
  rw [hvar]
  linarith only [h]

theorem pair_le_weighted_variance {ι : Type*} [Fintype ι] {w x : ι → ℝ}
    {i j : ι} (hij : i ≠ j) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ k, 0 ≤ w k) (hi : δ ≤ w i) (hj : δ ≤ w j) (m : ℝ) :
    δ / 2 * (x i - x j)^2 ≤ ∑ k, w k * (x k - m)^2 := by
  classical
  have hd : (x i - x j)^2 ≤ 2 * ((x i - m)^2 + (x j - m)^2) := by
    nlinarith only [sq_nonneg (x i + x j - 2*m)]
  have hw₂ : w i * (x i - m)^2 + w j * (x j - m)^2 ≤
      ∑ k, w k * (x k - m)^2 := by
    have h : (∑ k ∈ ({i,j} : Finset ι), w k * (x k - m)^2) ≤
        ∑ k, w k * (x k - m)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro k _ _
        exact mul_nonneg (hw k) (sq_nonneg _))
    simpa [hij] using h
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ δ/2 by positivity),
    mul_le_mul_of_nonneg_right hi (sq_nonneg (x i - m)),
    mul_le_mul_of_nonneg_right hj (sq_nonneg (x j - m)), hw₂]

/-- Two separated likelihood-ratio rows with positive mixture weights impose
a quantitative loss in the relative entropy of the mixture. -/
theorem relEntropy_mixture_pair_gap {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → ℝ) (x : ι → α → ℝ) (q : α → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hws : ∑ k, w k = 1) (hq : ∀ y, 0 < q y)
    (hx : ∀ k y, x k y ∈ Set.Icc (1/3 : ℝ) 2)
    {i j : ι} (hij : i ≠ j) {δ : ℝ} (hδ : 0 ≤ δ)
    (hi : δ ≤ w i) (hj : δ ≤ w j) :
    relEntropy (fun y => q y * (∑ k, w k * x k y)) q +
        δ / 8 * (∑ y, q y * (x i y - x j y)^2) ≤
      ∑ k, w k * relEntropy (fun y => q y * x k y) q := by
  classical
  let m (y : α) := ∑ k, w k * x k y
  change relEntropy (fun y => q y * m y) q + _ ≤ _
  have hg (y : α) : q y * m y * Real.log (m y) / Real.log 2 +
      δ / 8 * (q y * (x i y - x j y)^2) ≤
        ∑ k, w k * (q y * x k y * Real.log (x k y) / Real.log 2) := by
    have h := mulLog_mixture_gap w (fun k => x k y) hw hws (fun k => hx k y)
    change m y * Real.log (m y) +
      (∑ k, w k * (x k y - m y)^2) / 4 ≤ _ at h
    have hv := pair_le_weighted_variance (x := fun k => x k y) hij hδ hw hi hj (m y)
    have hh : m y * Real.log (m y) + δ/8 * (x i y - x j y)^2 ≤
        ∑ k, w k * (x k y * Real.log (x k y)) := by
      linarith only [h,hv]
    have hh' := mul_le_mul_of_nonneg_left hh (hq y).le
    have hlcache : 0 ≤ δ/8 * (q y * (x i y - x j y)^2) :=
      mul_nonneg (div_nonneg hδ (by norm_num))
        (mul_nonneg (hq y).le (sq_nonneg _))
    have hmin := mul_le_mul_of_nonneg_left log_two_le_one hlcache
    have hr : (∑ k, w k * (q y * x k y * Real.log (x k y) / Real.log 2)) *
        Real.log 2 = q y * (∑ k, w k * (x k y * Real.log (x k y))) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      field_simp [log_two_pos.ne']
    apply (mul_le_mul_iff_left₀ log_two_pos).1
    rw [hr, add_mul, div_mul_cancel₀ _ log_two_pos.ne']
    nlinarith only [hh', hmin]
  unfold relEntropy
  have hcancel (y : α) (v : ℝ) : q y * v / q y = v := by
    exact mul_div_cancel_left₀ v (hq y).ne'
  simp only [hcancel]
  calc
    _ = ∑ y, (q y * m y * Real.log (m y) / Real.log 2 +
        δ / 8 * (q y * (x i y - x j y)^2)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ y, ∑ k, w k * (q y * x k y * Real.log (x k y) / Real.log 2) :=
      Finset.sum_le_sum (fun y _ => hg y)
    _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm

/-- Ordinary convexity of finite KL divergence in its first distribution. -/
theorem relEntropy_mixture_le {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → ℝ) (P : ι → α → ℝ) (q : α → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hws : ∑ k, w k = 1)
    (hq : ∀ y, 0 < q y) (hP : ∀ k y, 0 ≤ P k y) :
    relEntropy (fun y => ∑ k, w k * P k y) q ≤ ∑ k, w k * relEntropy (P k) q := by
  let x (y : α) := ∑ k, w k * P k y
  have hg (y : α) :
      x y * Real.log (x y / q y) / Real.log 2 ≤
        ∑ k, w k * (P k y * Real.log (P k y / q y) / Real.log 2) := by
    have hn (k) : P k y / q y ∈ Set.Ici (0 : ℝ) := div_nonneg (hP k y) (hq y).le
    have hj := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w)
      (p := fun k => P k y / q y) (fun k _ => hw k) hws (fun k _ => hn k)
    simp only [smul_eq_mul, ← mul_div_assoc, ← Finset.sum_div] at hj
    change (x y / q y) * Real.log (x y / q y) ≤ _ at hj
    calc
      _ = (q y / Real.log 2) * ((x y / q y) * Real.log (x y / q y)) := by
        field_simp [(hq y).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (div_pos (hq y) log_two_pos).le
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp [(hq y).ne']
  unfold relEntropy
  calc
    _ ≤ ∑ y, ∑ k, w k * (P k y * Real.log (P k y / q y) / Real.log 2) :=
      Finset.sum_le_sum (fun y _ => hg y)
    _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm

theorem absLog_le_two {x : ℝ} (hx : x ∈ Set.Icc (1/3 : ℝ) 2) :
    |Real.log x| ≤ 2 := by
  have hx₀ : 0 < x := by linarith [hx.1]
  have hu := Real.log_le_sub_one_of_pos hx₀
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [Real.log_inv] at hl
  have hi : x⁻¹ ≤ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ hx₀]
    linarith [hx.1]
  exact abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩

theorem mulLog_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (1/3 : ℝ) 2)
    (hy : y ∈ Set.Icc (1/3 : ℝ) 2) :
    |x * Real.log x - y * Real.log y| ≤ 3 * |x - y| := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc (1/3 : ℝ) 2) :
      HasDerivAt (fun z => z * Real.log z) (Real.log z + 1) z :=
    Real.hasDerivAt_mul_log (by linarith [hz.1])
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) ?_ (convex_Icc _ _) hy hx
  intro z hz
  rw [(hd z hz).deriv, Real.norm_eq_abs]
  have hlog := abs_le.mp (absLog_le_two hz)
  exact abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩

theorem abs_relEntropy_ratio_sub_le {α : Type*} [Fintype α] (q x z : α → ℝ)
    (hq : ∀ y, 0 < q y) (hx : ∀ y, x y ∈ Set.Icc (1/3 : ℝ) 2)
    (hz : ∀ y, z y ∈ Set.Icc (1/3 : ℝ) 2) :
    |relEntropy (fun y => q y * x y) q - relEntropy (fun y => q y * z y) q| ≤
      6 * (∑ y, q y * |x y - z y|) := by
  have hcancel (y : α) (v : ℝ) : q y * v / q y = v :=
    mul_div_cancel_left₀ v (hq y).ne'
  unfold relEntropy
  simp only [hcancel]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hdiff : q y * x y * Real.log (x y) / Real.log 2 -
      q y * z y * Real.log (z y) / Real.log 2 =
      q y * (x y * Real.log (x y) - z y * Real.log (z y)) / Real.log 2 := by ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (hq y), abs_of_pos log_two_pos]
  apply (div_le_iff₀ log_two_pos).2
  have h1 := mul_le_mul_of_nonneg_left (mulLog_lipschitz (hx y) (hz y)) (hq y).le
  have h2 := mul_le_mul_of_nonneg_left one_half_le_log_two
    (show 0 ≤ 6*(q y * |x y - z y|) by
      exact mul_nonneg (by norm_num) (mul_nonneg (hq y).le (abs_nonneg _)))
  nlinarith only [h1,h2]

/-- A sharper perturbation estimate when the comparison distribution agrees
with the reference except on entries subject to a smaller perturbation. -/
theorem abs_relEntropy_sub_le_of_ratio_near {α : Type*} [Fintype α] {P R Q : α → ℝ}
    (hP : ∀ i, 0 < P i) (hR : ∀ i, 0 < R i) (hQ : ∀ i, 0 < Q i)
    (hPSum : ∑ i, P i = 1) (hRSum : ∑ i, R i = 1) (hQSum : ∑ i, Q i = 1)
    (hRatio : ∀ i, R i / Q i ∈ Set.Icc (1/3 : ℝ) 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_near : ∀ i, |P i - R i| ≤ a * Q i)
    (hb_near : ∀ i, R i ≠ Q i → |P i - R i| ≤ b * Q i) :
    |relEntropy P Q - relEntropy R Q| ≤ 6 * a^2 + 4 * b := by
  have hs (i) : (P i - R i)^2 / R i / Real.log 2 ≤ (6 * a^2) * Q i := by
    have hQi := hQ i
    have ha' := ha_near i
    have hd : (P i - R i)^2 ≤ (a * Q i)^2 := by
      rwa [sq_le_sq, abs_of_nonneg (mul_nonneg ha hQi.le)]
    have hl := (le_div_iff₀ (hQ i)).1 (hRatio i).1
    apply (div_le_iff₀ log_two_pos).2
    apply (div_le_iff₀ (hR i)).2
    have hm (x : ℝ) (hx : 0 ≤ x) :=
      mul_le_mul_of_nonneg_left one_half_le_log_two hx
    have hstep := hm ((6 * a^2) * Q i) (by positivity)
    have hreach :=
      mul_le_mul_of_nonneg_right hstep (hR i).le
    have hl' := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (3 * a^2) * Q i by positivity)
    nlinarith only [hd, hreach, hl']
  have hD : relEntropy P R ≤ 6 * a^2 := by
    calc
      _ ≤ ∑ i, (P i - R i)^2 / R i / Real.log 2 :=
        relEntropy_le_chiSq hP hR hPSum hRSum
      _ ≤ ∑ i, (6 * a^2) * Q i := Finset.sum_le_sum (fun i _ => hs i)
      _ = _ := by rw [← Finset.mul_sum, hQSum, mul_one]
  have ht (i) : |(P i - R i) * Real.log (R i / Q i) / Real.log 2| ≤ (4 * b) * Q i := by
    have hQi := hQ i
    by_cases he : R i = Q i
    · simp [he, (hQ i).ne']
      positivity
    rw [abs_div, abs_mul, abs_of_pos log_two_pos]
    apply (div_le_iff₀ log_two_pos).2
    have h₁ := mul_le_mul (hb_near i he) (absLog_le_two (hRatio i))
      (abs_nonneg _) (mul_nonneg hb (hQ i).le)
    have h₂ := mul_le_mul_of_nonneg_left one_half_le_log_two
      (show 0 ≤ (4*b) * Q i by positivity)
    nlinarith only [h₁,h₂]
  have hCross : |∑ i, (P i - R i) * Real.log (R i / Q i) / Real.log 2| ≤ 4 * b := by
    calc
      _ ≤ ∑ i, |(P i - R i) * Real.log (R i / Q i) / Real.log 2| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i, (4*b) * Q i := Finset.sum_le_sum (fun i _ => ht i)
      _ = _ := by rw [← Finset.mul_sum, hQSum, mul_one]
  rw [relEntropy_sub hP hR hQ]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (relEntropy_nonneg hP hR hPSum hRSum)]
  exact add_le_add hD hCross

end FeedbackGain
