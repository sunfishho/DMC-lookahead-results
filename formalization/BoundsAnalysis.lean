import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

set_option maxRecDepth 6000

namespace FeedbackGain

open scoped BigOperators
open Set

noncomputable def epsilon : ℝ := (1 / 2 : ℝ)^60

theorem epsilon_pos : 0 < epsilon := by unfold epsilon; positivity
theorem epsilon_lt_one : epsilon < 1 := by norm_num [epsilon]

def meanInterval : Set ℝ := Icc (-14) 14

noncomputable def bias (u : ℝ) := (3 / 4 : ℝ) + epsilon * u / 2

noncomputable def potentialF (u : ℝ) : ℝ :=
  (1 - Real.binEntropy (bias u) / Real.log 2) / 2

noncomputable def potentialFPrime (u : ℝ) : ℝ :=
  epsilon * (Real.log (bias u) - Real.log (1 - bias u)) / (4 * Real.log 2)

noncomputable def potentialFSecond (u : ℝ) : ℝ :=
  epsilon^2 / (8 * Real.log 2 * bias u * (1 - bias u))

theorem logTwo_bounds : (2/3 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 by norm_num)
    norm_num at h
    exact h.le
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h

theorem bias_bounds {u : ℝ} (hu : u ∈ meanInterval) :
    (2/3 : ℝ) ≤ bias u ∧ bias u ≤ 4/5 := by
  rcases hu with ⟨hl, hr⟩
  norm_num [bias, epsilon]
  constructor <;> linarith

theorem hasDerivAt_bias (u : ℝ) : HasDerivAt bias (epsilon / 2) u := by
  unfold bias
  have h : HasDerivAt (fun x : ℝ => epsilon * x / 2) (epsilon / 2) u := by
    simpa using ((hasDerivAt_id u).const_mul epsilon).div_const (2 : ℝ)
  exact h.const_add ((3 : ℝ)/4)

theorem potentialF_hasDerivAt {u : ℝ} (hu : u ∈ meanInterval) :
    HasDerivAt potentialF (potentialFPrime u) u := by
  obtain ⟨hl, hr⟩ := bias_bounds hu
  have hb := Real.hasDerivAt_binEntropy (p := bias u) (by linarith) (by linarith)
  have hd := ((((hb.comp u (hasDerivAt_bias u)).div_const (Real.log 2)).const_sub 1).div_const 2)
  convert hd using 1 <;> first | rfl | (unfold potentialFPrime; ring)

theorem potentialFPrime_hasDerivAt {u : ℝ} (hu : u ∈ meanInterval) :
    HasDerivAt potentialFPrime (potentialFSecond u) u := by
  obtain ⟨hl, hr⟩ := bias_bounds hu
  have h₁ : 0 < bias u := by linarith
  have h₂ : 0 < 1 - bias u := by linarith
  have hlog₁ := (Real.hasDerivAt_log h₁.ne').comp u (hasDerivAt_bias u)
  have hlog₂ := (Real.hasDerivAt_log h₂.ne').comp u ((hasDerivAt_bias u).const_sub 1)
  have hd := ((hlog₁.sub hlog₂).const_mul epsilon).div_const (4 * Real.log 2)
  convert hd using 1 <;> first
  | rfl
  | unfold potentialFSecond
    field_simp [h₁.ne', h₂.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring

theorem potentialFPrime_bounds {u : ℝ} (hu : u ∈ meanInterval) :
    epsilon / 4 ≤ potentialFPrime u ∧ potentialFPrime u ≤ epsilon / 2 := by
  obtain ⟨hl, hr⟩ := bias_bounds hu
  have hp : 0 < bias u := by linarith
  have hq : 0 < 1 - bias u := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdL : (2 : ℝ) ≤ bias u / (1 - bias u) := by
    apply (le_div_iff₀ hq).2
    linarith
  have hdR : bias u / (1 - bias u) ≤ 4 := by
    apply (div_le_iff₀ hq).2
    linarith
  have hlogL := Real.log_le_log (by norm_num) hdL
  have hlogR := Real.log_le_log (div_pos hp hq) hdR
  rw [Real.log_div hp.ne' hq.ne'] at hlogL hlogR
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog4] at hlogR
  unfold potentialFPrime
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hlogL epsilon_pos.le]
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hlogR epsilon_pos.le]

theorem potentialFSecond_bounds {u : ℝ} (hu : u ∈ meanInterval) :
    0 < potentialFSecond u ∧ potentialFSecond u ≤ 2 * epsilon^2 := by
  obtain ⟨hl, hr⟩ := bias_bounds hu
  have hp : 0 < bias u := by linarith
  have hq : 0 < 1 - bias u := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : (2/3 : ℝ) * (1/5) ≤ bias u * (1 - bias u) :=
    mul_le_mul hl (by linarith) (by norm_num) hp.le
  have hden : (1/2 : ℝ) ≤ 8 * Real.log 2 * bias u * (1 - bias u) := by
    have hh := mul_le_mul logTwo_bounds.1 hprod (by norm_num) hlog.le
    linarith only [hh]
  unfold potentialFSecond
  constructor
  · exact div_pos (pow_pos epsilon_pos _) (by positivity)
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*epsilon^2 by positivity)]

theorem potentialF_continuous : Continuous potentialF := by
  unfold potentialF bias
  fun_prop

theorem potentialF_strictMono : StrictMonoOn potentialF meanInterval := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (-14) 14) potentialF_continuous.continuousOn
  intro u hu
  have hui : u ∈ meanInterval := interior_subset hu
  rw [(potentialF_hasDerivAt hui).deriv]
  exact (div_pos epsilon_pos (by norm_num)).trans_le (potentialFPrime_bounds hui).1

private theorem deriv_eq_locally {u : ℝ} (hu : u ∈ interior meanInterval) :
    deriv potentialF =ᶠ[nhds u] potentialFPrime := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hu] with x hx
  exact (potentialF_hasDerivAt hx).deriv

theorem potentialF_convex : ConvexOn ℝ meanInterval potentialF := by
  apply convexOn_of_deriv2_nonneg (convex_Icc (-14) 14) potentialF_continuous.continuousOn
  · intro u hu
    exact (potentialF_hasDerivAt (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    exact ((potentialFPrime_hasDerivAt (interior_subset hu)).congr_of_eventuallyEq
      (deriv_eq_locally hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hui : u ∈ meanInterval := interior_subset hu
    change 0 ≤ deriv (deriv potentialF) u
    rw [(deriv_eq_locally hu).deriv_eq, (potentialFPrime_hasDerivAt hui).deriv]
    exact (potentialFSecond_bounds hui).1.le

/-- Mean value between two points of the interval, in either order. -/
private theorem interval_meanValue {f f' : ℝ → ℝ}
    (h : ∀ z ∈ meanInterval, HasDerivAt f (f' z) z)
    {x y : ℝ} (hx : x ∈ meanInterval) (hy : y ∈ meanInterval) :
    ∃ z ∈ meanInterval, |z - x| ≤ |y - x| ∧ f y - f x = f' z * (y - x) := by
  have aux {a b : ℝ} (ha : a ∈ meanInterval) (hb : b ∈ meanInterval) (hab : a < b) :
      ∃ z ∈ Ioo a b, f b - f a = f' z * (b - a) := by
    have hsub : Icc a b ⊆ meanInterval := Icc_subset_Icc ha.1 hb.2
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun c hc => (h c (hsub hc)).continuousAt.continuousWithinAt)
      (fun c hc => h c (hsub (Ioo_subset_Icc_self hc)))
    exact ⟨z, hz, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨z, hz, he⟩ := aux hx hy hxy
    refine ⟨z, ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩, ?_, he⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le), abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    linarith [hz.2]
  · exact ⟨x, hx, by simp⟩
  · obtain ⟨z, hz, he⟩ := aux hy hx hyx
    refine ⟨z, ⟨hy.1.trans hz.1.le, hz.2.le.trans hx.2⟩, ?_, ?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hz.2.le), abs_of_nonpos (sub_nonpos.mpr hyx.le)]
      linarith [hz.1]
    · rw [show y - x = -(x - y) by ring, mul_neg, ← he]
      ring

theorem potentialF_mvt {x y : ℝ} (hx : x ∈ meanInterval) (hy : y ∈ meanInterval) :
    ∃ z ∈ meanInterval, |z - x| ≤ |y - x| ∧
      potentialF y - potentialF x = potentialFPrime z * (y - x) :=
  interval_meanValue (fun _ => potentialF_hasDerivAt) hx hy

theorem potentialF_lipschitz {x y : ℝ} (hx : x ∈ meanInterval) (hy : y ∈ meanInterval) :
    |potentialF y - potentialF x| ≤ (epsilon/2) * |y - x| := by
  obtain ⟨z, hz, -, he⟩ := potentialF_mvt hx hy
  have h₁ : 0 ≤ potentialFPrime z :=
    (div_nonneg epsilon_pos.le (by norm_num)).trans (potentialFPrime_bounds hz).1
  rw [he, abs_mul, abs_of_nonneg h₁]
  exact mul_le_mul_of_nonneg_right (potentialFPrime_bounds hz).2 (abs_nonneg _)

theorem potentialFPrime_lipschitz {x y : ℝ} (hx : x ∈ meanInterval) (hy : y ∈ meanInterval) :
    |potentialFPrime y - potentialFPrime x| ≤ (2*epsilon^2) * |y - x| := by
  obtain ⟨z, hz, -, he⟩ := interval_meanValue (fun _ => potentialFPrime_hasDerivAt) hx hy
  rw [he, abs_mul, abs_of_pos (potentialFSecond_bounds hz).1]
  exact mul_le_mul_of_nonneg_right (potentialFSecond_bounds hz).2 (abs_nonneg _)

theorem potentialF_linear_error {u x y : ℝ}
    (hu : u ∈ meanInterval) (hx : x ∈ meanInterval) (hy : y ∈ meanInterval) :
    |potentialF y - potentialF x - potentialFPrime u * (y - x)| ≤
      2 * epsilon^2 * (|y-x| + |x-u|) * |y-x| := by
  obtain ⟨z, hz, hd, he⟩ := potentialF_mvt hx hy
  rw [he, ← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (potentialFPrime_lipschitz hu hz).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg epsilon))
  have hs := abs_add_le (z-x) (x-u)
  rw [show z-x+(x-u)=z-u by ring] at hs
  exact hs.trans (add_le_add hd le_rfl)

end FeedbackGain
