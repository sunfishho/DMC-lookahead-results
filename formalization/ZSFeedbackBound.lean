import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! The scalar entropy estimate for the fair binary next state.

The potential is the minimum of four affine functions. Multiplying it
by an output probability before substituting the posterior turns it into
a minimum of linear functions of the two joint probabilities. This
gives the concavity needed to check the four corners of the input square. -/

noncomputable section

namespace FeedbackGain.ZS

open Set

def a : ℝ := Real.binEntropy (1/4)
def b : ℝ := Real.binEntropy (1/8)
def g : ℝ := (Real.log 2 + b)/2

private theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

theorem a_formula : a = 2 * Real.log 2 - (3/4) * Real.log 3 := by
  unfold a Real.binEntropy
  norm_num
  rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  ring

theorem b_formula : b = 3 * Real.log 2 - (7/8) * Real.log 7 := by
  unfold b Real.binEntropy
  norm_num
  rw [Real.log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)]
  rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
  ring

theorem b_gt_third : Real.log 2 / 3 < b := by
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 8)
  rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  rw [b_formula]
  linarith [log_two_pos]

theorem b_lt_two_thirds : b < 2 * Real.log 2 / 3 := by
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 2^8)
    (by norm_num : (2 : ℝ)^8 < 7^3)
  simp only [Real.log_pow] at hlog
  norm_num at hlog
  rw [b_formula]
  linarith

theorem a_gt_g : g < a := by
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 3^12)
    (by norm_num : (3 : ℝ)^12 < 7^7)
  simp only [Real.log_pow] at hlog
  norm_num at hlog
  unfold g
  rw [a_formula, b_formula]
  linarith

theorem b_pos : 0 < b := by linarith [b_gt_third, log_two_pos]
theorem b_lt_g : b < g := by unfold g; linarith [b_lt_two_thirds, log_two_pos]
theorem g_lt_twice_b : g < 2*b := by unfold g; linarith [b_gt_third]
theorem g_pos : 0 < g := b_pos.trans b_lt_g
theorem g_lt_logTwo : g < Real.log 2 := by unfold g; linarith [b_lt_two_thirds, log_two_pos]

def perspective (x y : ℝ) : ℝ :=
  min (min (4*b*x) (4*b*y))
    (min ((2*b-g)*(x+y) + 4*(g-b)*x) ((2*b-g)*(x+y) + 4*(g-b)*y))

def V (p : ℝ) : ℝ := perspective (1-p) p

theorem perspective_comm (x y : ℝ) : perspective x y = perspective y x := by
  unfold perspective
  rw [add_comm x y, min_comm (4*b*x), min_comm (_ + 4*(g-b)*x)]

theorem V_symm (p : ℝ) : V (1-p) = V p := by
  unfold V
  rw [show 1-(1-p)=p by ring, perspective_comm]

theorem perspective_mul (c x y : ℝ) (hc : 0 ≤ c) :
    perspective (c*x) (c*y) = c * perspective x y := by
  unfold perspective
  simp only [mul_min_of_nonneg _ _ hc]
  congr 2 <;> ring

theorem perspective_eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    perspective x y = (x+y) * V (y/(x+y)) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy', perspective]
  · rw [V, ← perspective_mul _ _ _ h.le,
      mul_div_cancel₀ _ h.ne']
    congr 1
    field_simp [h.ne']
    ring

theorem V_left {p : ℝ} (hp : p ≤ 1/2) :
    V p = min (4*b*p) (2*b-g + 4*(g-b)*p) := by
  have hxy : p ≤ 1-p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) b_pos.le)
  have h₂ := mul_le_mul_of_nonneg_left hxy
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr b_lt_g.le))
  have h₂' : 2*b-g+4*(g-b)*p ≤ 2*b-g+4*(g-b)*(1-p) := by linarith
  unfold V perspective
  rw [show 1-p+p=1 by ring, mul_one, min_eq_right h₁, min_eq_right h₂']

theorem V_first {p : ℝ} (hp : p ≤ 1/4) : V p = 4*b*p := by
  rw [V_left (by linarith)]
  apply min_eq_left
  have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ 4*(2*b-g) by linarith [g_lt_twice_b])
  linarith only [h]

theorem V_second {p : ℝ} (hl : 1/4 ≤ p) (hr : p ≤ 1/2) :
    V p = 2*b-g + 4*(g-b)*p := by
  rw [V_left hr]
  apply min_eq_right
  have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*(2*b-g) by linarith [g_lt_twice_b])
  linarith only [h]

@[simp] theorem V_zero : V 0 = 0 := by rw [V_first (by norm_num)]; ring
@[simp] theorem V_one : V 1 = 0 := by simpa using V_symm 0
@[simp] theorem V_quarter : V (1/4) = b := by rw [V_first le_rfl]; ring
@[simp] theorem V_half : V (1/2) = g := by rw [V_second (by norm_num) le_rfl]; ring

theorem V_le_g (p : ℝ) : V p ≤ g := by
  suffices h : ∀ x : ℝ, x ≤ 1/2 → V x ≤ g by
    by_cases hp : p ≤ 1/2
    · exact h p hp
    · rw [← V_symm p]
      exact h (1-p) (by linarith)
  intro x hx
  rw [V_left hx]
  apply min_le_of_right_le
  have ht := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr b_lt_g.le))
  linarith only [ht]

theorem V_nonneg {p : ℝ} (hp : p ∈ Icc 0 1) : 0 ≤ V p := by
  have hb := b_pos
  have hc := sub_pos.mpr b_lt_g
  have hd := sub_pos.mpr g_lt_twice_b
  have hp₀ := hp.1
  have hp₁ : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  unfold V perspective
  exact le_min (le_min (by positivity) (by positivity))
    (le_min (by positivity) (by positivity))

/-- Entropy plus the expected next potential, with a fair next state and
    output-one probabilities `q0` and `q1` in its two states. -/
def oneUseEntropy (q0 q1 : ℝ) : ℝ :=
  Real.binEntropy ((q0+q1)/2) + perspective (q0/2) (q1/2) +
    perspective ((1-q0)/2) ((1-q1)/2)

theorem oneUseEntropy_bayes (q0 q1 : ℝ) (h0 : q0 ∈ Icc 0 1) (h1 : q1 ∈ Icc 0 1) :
    oneUseEntropy q0 q1 = Real.binEntropy ((q0+q1)/2) +
      ((q0+q1)/2) * V (q1/(q0+q1)) +
      (1-(q0+q1)/2) * V ((1-q1)/(2-q0-q1)) := by
  unfold oneUseEntropy
  rw [perspective_eq _ _ (div_nonneg h0.1 (by norm_num)) (div_nonneg h1.1 (by norm_num)),
    perspective_eq _ _ (div_nonneg (sub_nonneg.mpr h0.2) (by norm_num))
      (div_nonneg (sub_nonneg.mpr h1.2) (by norm_num))]
  rw [show q0/2+q1/2=(q0+q1)/2 by ring,
    show (1-q0)/2+(1-q1)/2=(2-q0-q1)/2 by ring]
  simp only [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show (2-q0-q1)/2=1-(q0+q1)/2 by ring]

theorem oneUseEntropy_swap (q0 q1 : ℝ) : oneUseEntropy q1 q0 = oneUseEntropy q0 q1 := by
  unfold oneUseEntropy
  rw [add_comm q1 q0, perspective_comm (q1/2), perspective_comm ((1-q1)/2)]

theorem oneUseEntropy_complement (q0 q1 : ℝ) :
    oneUseEntropy (1-q0) (1-q1) = oneUseEntropy q0 q1 := by
  unfold oneUseEntropy
  rw [show (1-q0+(1-q1))/2=1-(q0+q1)/2 by ring, Real.binEntropy_one_sub,
    sub_sub_cancel, sub_sub_cancel]
  ring

private theorem min_mix (l x0 x1 y0 y1 : ℝ) (hL : 0 ≤ l) (hR : l ≤ 1) :
    (1-l)*min x0 y0 + l*min x1 y1 ≤
      min ((1-l)*x0+l*x1) ((1-l)*y0+l*y1) :=
  le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr hR))
      (mul_le_mul_of_nonneg_left (min_le_left ..) hL))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right ..) (sub_nonneg.mpr hR))
      (mul_le_mul_of_nonneg_left (min_le_right ..) hL))

theorem perspective_mix (x0 y0 x1 y1 l : ℝ) (hl : l ∈ Icc 0 1) :
    (1-l)*perspective x0 y0 + l*perspective x1 y1 ≤
      perspective ((1-l)*x0+l*x1) ((1-l)*y0+l*y1) := by
  unfold perspective
  apply (min_mix l _ _ _ _ hl.1 hl.2).trans
  apply min_le_min
  · apply (min_mix l _ _ _ _ hl.1 hl.2).trans
    apply min_le_min <;> (apply le_of_eq; ring)
  · apply (min_mix l _ _ _ _ hl.1 hl.2).trans
    apply min_le_min <;> (apply le_of_eq; ring)

theorem V_mix (p q l : ℝ) (hl : l ∈ Icc 0 1) :
    (1-l)*V p + l*V q ≤ V ((1-l)*p+l*q) := by
  have h := perspective_mix (1-p) p (1-q) q l hl
  unfold V
  rw [show 1-((1-l)*p+l*q)=(1-l)*(1-p)+l*(1-q) by ring]
  exact h

theorem V_concave : ConcaveOn ℝ (Icc 0 1) V := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro p _ q _ u v hu hv huv
  have hmix := V_mix p q v ⟨hv, by linarith⟩
  rw [show u = 1-v by linarith]
  exact hmix

private theorem entropy_mix (p q l : ℝ) (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hl : l ∈ Icc 0 1) :
    (1-l)*Real.binEntropy p + l*Real.binEntropy q ≤
      Real.binEntropy ((1-l)*p+l*q) := by
  simpa only [smul_eq_mul] using
    Real.strictConcave_binEntropy.concaveOn.2 hp hq (sub_nonneg.mpr hl.2) hl.1
      (show (1-l)+l=1 by ring)

theorem oneUseEntropy_mix (q0 q1 r0 r1 l : ℝ)
    (hq0 : q0 ∈ Icc 0 1) (hq1 : q1 ∈ Icc 0 1)
    (hr0 : r0 ∈ Icc 0 1) (hr1 : r1 ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    (1-l)*oneUseEntropy q0 q1 + l*oneUseEntropy r0 r1 ≤
      oneUseEntropy ((1-l)*q0+l*r0) ((1-l)*q1+l*r1) := by
  have ha : (q0+q1)/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hq0.1, hq1.1], by linarith [hq0.2, hq1.2]⟩
  have hb : (r0+r1)/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hr0.1, hr1.1], by linarith [hr0.2, hr1.2]⟩
  have hA := entropy_mix _ _ l ha hb hl
  have hB := perspective_mix (q0/2) (q1/2) (r0/2) (r1/2) l hl
  have hC := perspective_mix ((1-q0)/2) ((1-q1)/2) ((1-r0)/2) ((1-r1)/2) l hl
  have h₀ (x y : ℝ) : (1-l)*(x/2)+l*(y/2) = ((1-l)*x+l*y)/2 := by ring
  have h₁ (x y : ℝ) : (1-l)*((1-x)/2)+l*((1-y)/2) = (1-((1-l)*x+l*y))/2 := by ring
  rw [h₀, h₀] at hB
  rw [h₁, h₁] at hC
  rw [show (1-l)*((q0+q1)/2)+l*((r0+r1)/2) =
    (((1-l)*q0+l*r0)+((1-l)*q1+l*r1))/2 by ring] at hA
  unfold oneUseEntropy
  linarith only [hA, hB, hC]

private theorem interpolate_ge {f : ℝ → ℝ} {x l r c d : ℝ}
    (hlr : l < r) (hxl : l ≤ x) (hxr : x ≤ r)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*f l+t*f r ≤ f ((1-t)*l+t*r))
    (hL : c+d*l ≤ f l) (hR : c+d*r ≤ f r) :
    c+d*x ≤ f x := by
  let t := (x-l)/(r-l)
  have ht : t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hlr.le)
    · apply (div_le_iff₀ (sub_pos.mpr hlr)).2
      linarith
  have hx : (1-t)*l+t*r=x := by
    unfold t
    field_simp [sub_ne_zero.mpr hlr.ne']
    ring
  have h := hJ t ht
  rw [hx] at h
  have hL' := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht.2)
  have hR' := mul_le_mul_of_nonneg_left hR ht.1
  have he : (1-t)*(c+d*l)+t*(c+d*r)=c+d*x := by
    rw [← hx]
    ring
  rw [← he]
  exact (add_le_add hL' hR').trans h

private theorem binEntropy_half : Real.binEntropy (1/2 : ℝ) = Real.log 2 := by
  rw [show (1/2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

theorem binEntropy_halved_ge_V {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    V p ≤ Real.binEntropy (p/2) := by
  have he : Real.binEntropy ((1/4:ℝ)/2) = b := by norm_num [b]
  have hJ {l r : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc 0 1) :
      (1-t)*Real.binEntropy (l/2)+t*Real.binEntropy (r/2) ≤
        Real.binEntropy (((1-t)*l+t*r)/2) := by
    have h := entropy_mix (l/2) (r/2) t
      ⟨by linarith [hl.1], by linarith [hl.2]⟩
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ ht
    rw [show ((1-t)*l+t*r)/2=(1-t)*(l/2)+t*(r/2) by ring]
    exact h
  by_cases h : p ≤ 1/4
  · rw [V_first h]
    have hh := interpolate_ge (f := fun x => Real.binEntropy (x/2))
      (l := 0) (r := 1/4) (x := p) (c := 0) (d := 4*b)
      (by norm_num) hp.1 h (hJ (by norm_num) (by norm_num))
      (by norm_num) (by rw [he]; linarith)
    linarith only [hh]
  · have hl : (1/4:ℝ) ≤ p := le_of_not_ge h
    rw [V_second hl hp.2]
    apply interpolate_ge (f := fun x => Real.binEntropy (x/2))
      (l := 1/4) (r := 1/2) (c := 2*b-g) (d := 4*(g-b))
      (by norm_num) hl hp.2 (hJ (by norm_num) (by norm_num))
    · rw [he]
      linarith
    · norm_num [a]
      exact (show 2*b-g+4*(g-b)*(1/2)=g by ring).le.trans a_gt_g.le

private theorem perspective_diagonal (x : ℝ) (hx : 0 ≤ x) :
    perspective x x = 2*x*g := by
  have h := perspective_mul (2*x) (1/2) (1/2) (by positivity)
  have hv : perspective (1/2) (1/2) = g := by
    have hV := V_half
    unfold V at hV
    norm_num at hV
    exact hV
  rw [hv, show 2*x*(1/2)=x by ring] at h
  exact h

theorem oneUseEntropy_diagonal (q : ℝ) (hq : q ∈ Icc 0 1) :
    oneUseEntropy q q = Real.binEntropy q + g := by
  unfold oneUseEntropy
  rw [perspective_diagonal _ (div_nonneg hq.1 (by norm_num)),
    perspective_diagonal _ (div_nonneg (sub_nonneg.mpr hq.2) (by norm_num)),
    show (q+q)/2=q by ring]
  ring

def copyEntropy (p : ℝ) : ℝ := oneUseEntropy (p/2) ((1+p)/2)

private theorem copyEntropy_half : copyEntropy (1/2) = 2*g := by
  have hV : V (3/4 : ℝ) = b := by
    rw [show (3/4:ℝ)=1-1/4 by norm_num, V_symm, V_quarter]
  unfold copyEntropy
  norm_num
  rw [oneUseEntropy_bayes _ _ (by norm_num) (by norm_num)]
  norm_num
  rw [hV, binEntropy_half]
  unfold g
  ring

private theorem copyEntropy_zero_ge : g ≤ copyEntropy 0 ∧ 2*b ≤ copyEntropy 0 := by
  have hv : b ≤ V (1/3 : ℝ) := by
    rw [V_second (by norm_num) (by norm_num)]
    linarith only [b_lt_g]
  unfold copyEntropy
  norm_num
  rw [oneUseEntropy_bayes _ _ (by norm_num) (by norm_num)]
  norm_num
  have h := a_gt_g
  unfold a at h
  constructor
  · linarith only [hv, h, b_pos]
  · unfold g at h
    linarith only [hv, h, b_lt_two_thirds]

private theorem copyEntropy_mix (p q l : ℝ) (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hl : l ∈ Icc 0 1) :
    (1-l)*copyEntropy p+l*copyEntropy q ≤ copyEntropy ((1-l)*p+l*q) := by
  unfold copyEntropy
  have h := oneUseEntropy_mix (p/2) ((1+p)/2) (q/2) ((1+q)/2) l
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by linarith [hp.1], by linarith [hp.2]⟩
    ⟨by linarith [hq.1], by linarith [hq.2]⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩ hl
  rw [show (1-l)*(p/2)+l*(q/2)=((1-l)*p+l*q)/2 by ring,
    show (1-l)*((1+p)/2)+l*((1+q)/2)=(1+((1-l)*p+l*q))/2 by ring] at h
  exact h

theorem copyEntropy_ge {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    g + V p ≤ copyEntropy p := by
  have hK₀ := copyEntropy_zero_ge
  have hK₂ := copyEntropy_half
  have hK₁ : g+b ≤ copyEntropy (1/4) := by
    have h := copyEntropy_mix 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    rw [hK₂] at h
    linarith only [h, hK₀.2]
  by_cases h : p ≤ 1/4
  · rw [V_first h]
    apply interpolate_ge (f := copyEntropy) (l := 0) (r := 1/4)
      (c := g) (d := 4*b) (by norm_num) hp.1 h
      (copyEntropy_mix _ _ · (by norm_num) (by norm_num) ·)
    · simpa using hK₀.1
    · linarith only [hK₁]
  · have hl : (1/4:ℝ) ≤ p := le_of_not_ge h
    rw [V_second hl hp.2, show g+(2*b-g+4*(g-b)*p)=2*b+4*(g-b)*p by ring]
    apply interpolate_ge (f := copyEntropy) (l := 1/4) (r := 1/2)
      (c := 2*b) (d := 4*(g-b)) (by norm_num) hl hp.2
      (copyEntropy_mix _ _ · (by norm_num) (by norm_num) ·)
    · linarith only [hK₁]
    · linarith only [hK₂]

private theorem entropy_upper_endpoint_ge {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    V p ≤ Real.binEntropy ((1+p)/2) := by
  have hsym : Real.binEntropy ((1+p)/2) = Real.binEntropy ((1-p)/2) := by
    rw [show (1+p)/2=1-(1-p)/2 by ring, Real.binEntropy_one_sub]
  rw [hsym]
  apply (binEntropy_halved_ge_V hp).trans
  apply Real.binEntropy_strictMonoOn.monotoneOn
  · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  · linarith [hp.2]

private theorem square_ge {l r c x y : ℝ} (hlr : l < r)
    (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hL : c ≤ oneUseEntropy l l) (hM : c ≤ oneUseEntropy l r)
    (hR : c ≤ oneUseEntropy r r) : c ≤ oneUseEntropy x y := by
  have hfix {s t : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc l r)
      (hl' : c ≤ oneUseEntropy l t) (hr' : c ≤ oneUseEntropy r t) :
      c ≤ oneUseEntropy s t := by
    have hc (u : ℝ) (hu : u ∈ Icc 0 1) :
        (1-u)*oneUseEntropy l t+u*oneUseEntropy r t ≤
          oneUseEntropy ((1-u)*l+u*r) t := by
      have hh := oneUseEntropy_mix l t r t u hl ht hr ht hu
      rw [show (1-u)*t+u*t=t by ring] at hh
      exact hh
    have h := interpolate_ge (f := fun u => oneUseEntropy u t) (d := 0) (c := c)
      hlr hs.1 hs.2 hc (by simpa using hl') (by simpa using hr')
    simpa using h
  have h₀ := hfix hl hx hL (by simpa only [oneUseEntropy_swap r l] using hM)
  have h₁ := hfix hr hx hM hR
  rw [oneUseEntropy_swap l x] at h₀
  rw [oneUseEntropy_swap r x] at h₁
  have hh := hfix (show x ∈ Icc 0 1 from ⟨hl.1.trans hx.1, hx.2.trans hr.2⟩) hy h₀ h₁
  simpa only [oneUseEntropy_swap x y] using hh

private theorem oneUseEntropy_ge_left (p q0 q1 : ℝ) (hp : p ∈ Icc (0:ℝ) (1/2))
    (hq0 : q0 ∈ Icc (p/2) ((1+p)/2)) (hq1 : q1 ∈ Icc (p/2) ((1+p)/2)) :
    g+V p ≤ oneUseEntropy q0 q1 := by
  have hl : p/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hr : (1+p)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  apply square_ge (by linarith : p/2 < (1+p)/2) hl hr hq0 hq1
  · rw [oneUseEntropy_diagonal _ hl]
    linarith only [binEntropy_halved_ge_V hp]
  · exact copyEntropy_ge hp
  · rw [oneUseEntropy_diagonal _ hr]
    linarith only [entropy_upper_endpoint_ge hp]

/-- Lemma 2: the entropy and expected next potential pay for the current
    potential and the baseline entropy, for every point of the input square. -/
theorem oneUseEntropy_ge (p q0 q1 : ℝ) (hp : p ∈ Icc (0:ℝ) 1)
    (hq0 : q0 ∈ Icc (p/2) ((1+p)/2)) (hq1 : q1 ∈ Icc (p/2) ((1+p)/2)) :
    g+V p ≤ oneUseEntropy q0 q1 := by
  by_cases h : p ≤ 1/2
  · exact oneUseEntropy_ge_left p q0 q1 ⟨hp.1, h⟩ hq0 hq1
  · have h' : 1-p ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hp.2], by linarith⟩
    have h₀ : 1-q0 ∈ Icc ((1-p)/2) ((1+(1-p))/2) :=
      ⟨by linarith [hq0.2], by linarith [hq0.1]⟩
    have h₁ : 1-q1 ∈ Icc ((1-p)/2) ((1+(1-p))/2) :=
      ⟨by linarith [hq1.2], by linarith [hq1.1]⟩
    simpa only [V_symm, oneUseEntropy_complement] using
      oneUseEntropy_ge_left (1-p) (1-q0) (1-q1) h' h₀ h₁

end FeedbackGain.ZS
