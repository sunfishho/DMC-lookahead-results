import ChannelTable
import MatrixThreshold
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic

/-! An explicit rational change of coordinates for the matrix reduction in the
    channel paper. It embeds the 19-dimensional product vector in the
    simultaneous nullspace of the sum and the state-label moment. -/

namespace FeedbackGain

open scoped Matrix

abbrev ChannelVector := State → ℚ
abbrev SourceMatrices := Fin 2 → Matrix (Fin 18) (Fin 18) ℚ
abbrev ChannelMatrices := Fin 2 → Matrix State State ℚ

def productStart : ChannelVector := fun s => 58 - stateLabel s ^ 2

def weightedSum {I : Type} [Fintype I] (c : I → ℚ) : (I → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, c i • LinearMap.proj i

@[simp] theorem weightedSum_apply {I : Type} [Fintype I] (c x : I → ℚ) :
    weightedSum c x = ∑ i, c i * x i := by
  simp [weightedSum, LinearMap.sum_apply, smul_eq_mul]

def vectorTotal : ChannelVector →ₗ[ℚ] ℚ := weightedSum (fun _ => 1)
def vectorMoment : ChannelVector →ₗ[ℚ] ℚ := weightedSum stateLabel

@[simp] theorem vectorTotal_apply (w : ChannelVector) :
    vectorTotal w = ∑ s, w s := by simp [vectorTotal]

@[simp] theorem vectorMoment_apply (w : ChannelVector) :
    vectorMoment w = ∑ s, stateLabel s * w s := by simp [vectorMoment]

def projectVector : ChannelVector →ₗ[ℚ] ChannelVector :=
  LinearMap.pi fun s =>
    LinearMap.proj s - (1/21 : ℚ) • vectorTotal -
      (stateLabel s / (21*58)) • vectorMoment

theorem projectVector_apply (w : ChannelVector) (s : State) :
    projectVector w s =
      w s - (1/21 : ℚ) * vectorTotal w - (stateLabel s / (21*58)) * vectorMoment w := by
  rfl

theorem projectVector_of_zero (w : ChannelVector) (h₁ : vectorTotal w = 0)
    (h₂ : vectorMoment w = 0) : projectVector w = w := by
  funext s
  simp only [projectVector_apply, h₁, h₂, mul_zero, sub_zero]

@[simp] theorem projectVector_one : projectVector (fun _ => 1) = 0 := by
  funext s
  simp [projectVector_apply, state_moments.1]

@[simp] theorem projectVector_label : projectVector stateLabel = 0 := by
  funext s
  have hm : vectorMoment stateLabel = 21 * 58 := by
    simpa [pow_two] using state_moments.2.1
  simp only [projectVector_apply, hm, vectorTotal_apply, state_moments.1,
    mul_zero, sub_zero, Pi.zero_apply]
  ring

/- The slots -12 and -11 enforce the two moment constraints.
   The slot 0 records the readout. The other 18 slots store the input vector. -/
def channelIndex : Fin 3 ⊕ Fin 18 ≃ State :=
  finSumFinEquiv.trans (Equiv.swap 2 9)

def freeState (i : Fin 18) : State := channelIndex (.inr i)

@[simp] theorem channelIndex_pivot₀ : channelIndex (.inl 0) = 0 := by decide
@[simp] theorem channelIndex_pivot₁ : channelIndex (.inl 1) = 1 := by decide
@[simp] theorem channelIndex_readout : channelIndex (.inl 2) = 9 := by decide

@[simp] theorem channelIndex_symm_pivot₀ : channelIndex.symm 0 = .inl 0 := by
  apply channelIndex.injective
  simp

@[simp] theorem channelIndex_symm_pivot₁ : channelIndex.symm 1 = .inl 1 := by
  apply channelIndex.injective
  simp

@[simp] theorem channelIndex_symm_readout : channelIndex.symm 9 = .inl 2 := by
  apply channelIndex.injective
  simp

theorem stateSum_chart (f : ChannelVector) :
    (∑ s, f s) = f 0 + f 1 + f 9 + ∑ i, f (freeState i) := by
  rw [← channelIndex.sum_comp f]
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, freeState]
  ring

def encodeReadout : ProductVector →ₗ[ℚ] ℚ :=
  ((1/18 : ℚ) • weightedSum (fun (_ : Fin 18) => 1) - LinearMap.proj 0).comp
    (LinearMap.fst ℚ PfaVector ℚ) + LinearMap.snd ℚ PfaVector ℚ

theorem encodeReadout_apply (z : ProductVector) :
    encodeReadout z = -readout z := by
  simp [encodeReadout, readout, smul_eq_mul]
  ring

def encodeFree : ProductVector →ₗ[ℚ] PfaVector :=
  LinearMap.pi fun i =>
    (LinearMap.proj i).comp (LinearMap.fst ℚ PfaVector ℚ) +
      (productStart (freeState i) / 58) • encodeReadout

def encodeFreeTotal : ProductVector →ₗ[ℚ] ℚ :=
  (weightedSum (fun _ => 1)).comp encodeFree + encodeReadout

def encodeFreeMoment : ProductVector →ₗ[ℚ] ℚ :=
  (weightedSum fun i => stateLabel (freeState i)).comp encodeFree

def encodeVector : ProductVector →ₗ[ℚ] ChannelVector :=
  LinearMap.pi fun s => match channelIndex.symm s with
  | .inl i => ![encodeFreeMoment + (11:ℚ) • encodeFreeTotal,
      -encodeFreeMoment - (12:ℚ) • encodeFreeTotal, encodeReadout] i
  | .inr i => (LinearMap.proj i).comp encodeFree

@[simp] theorem encodeVector_free (z : ProductVector) (i : Fin 18) :
    encodeVector z (freeState i) = encodeFree z i := by
  simp [encodeVector, freeState]

theorem encodeVector_pivot₀ (z : ProductVector) :
    encodeVector z 0 = encodeFreeMoment z + 11 * encodeFreeTotal z := by
  simp [encodeVector, smul_eq_mul]

theorem encodeVector_pivot₁ (z : ProductVector) :
    encodeVector z 1 = -encodeFreeMoment z - 12 * encodeFreeTotal z := by
  simp [encodeVector, smul_eq_mul]

theorem encodeVector_readout (z : ProductVector) : encodeVector z 9 = encodeReadout z := by
  simp [encodeVector]

@[simp] theorem encodeVector_total (z : ProductVector) :
    vectorTotal (encodeVector z) = 0 := by
  simp only [vectorTotal_apply, stateSum_chart, encodeVector_pivot₀, encodeVector_pivot₁,
    encodeVector_readout, encodeVector_free]
  simp [encodeFreeTotal, encodeFreeMoment]
  ring

@[simp] theorem encodeVector_moment (z : ProductVector) :
    vectorMoment (encodeVector z) = 0 := by
  have h0 : stateLabel 0 = -12 := by decide
  have h1 : stateLabel 1 = -11 := by decide
  have h9 : stateLabel 9 = 0 := by decide
  simp only [vectorMoment_apply]
  rw [stateSum_chart (fun s => stateLabel s * encodeVector z s)]
  simp only [h0, h1, h9, encodeVector_pivot₀, encodeVector_pivot₁, encodeVector_readout,
    encodeVector_free, zero_mul]
  simp [encodeFreeTotal, encodeFreeMoment]
  ring

@[simp] theorem projectVector_encode (z : ProductVector) :
    projectVector (encodeVector z) = encodeVector z :=
  projectVector_of_zero _ (encodeVector_total z) (encodeVector_moment z)

def decodeFree : ChannelVector →ₗ[ℚ] PfaVector :=
  LinearMap.pi fun i =>
    LinearMap.proj (freeState i) - (productStart (freeState i) / 58) • LinearMap.proj 9

def decodeVector : ChannelVector →ₗ[ℚ] ProductVector :=
  decodeFree.prod ((((LinearMap.proj 0) -
    (1/18 : ℚ) • weightedSum (fun (_ : Fin 18) => 1)).comp decodeFree) + LinearMap.proj 9)

@[simp] theorem decodeFree_encode (z : ProductVector) :
    decodeFree (encodeVector z) = z.1 := by
  funext i
  simp [decodeFree, encodeFree, encodeVector_readout, smul_eq_mul]

@[simp] theorem decodeVector_encode (z : ProductVector) :
    decodeVector (encodeVector z) = z := by
  apply Prod.ext
  · simp [decodeVector]
  · simp [decodeVector, encodeVector_readout, encodeReadout_apply, readout, smul_eq_mul]
    ring

theorem encodeVector_seed : encodeVector seed = productStart := by
  have h0 : stateLabel 0 = -12 := by decide
  have h1 : stateLabel 1 = -11 := by decide
  have h9 : stateLabel 9 = 0 := by decide
  have hfree (i : Fin 18) : encodeVector seed (freeState i) = productStart (freeState i) := by
    have hs : seed.1 i = 0 := rfl
    simp [encodeFree, encodeReadout_apply, seed_readout, hs, smul_eq_mul]
  have hr : encodeVector seed 9 = productStart 9 := by
    simp [encodeVector_readout, encodeReadout_apply, seed_readout, productStart, h9]
  have htotal : vectorTotal productStart = 0 := by
    simp [productStart, Finset.sum_sub_distrib, state_moments.2.1]
  have hmoment : vectorMoment productStart = 0 := by
    rw [vectorMoment_apply]
    calc
      (∑ s, stateLabel s * productStart s) =
          ∑ s, (58 * stateLabel s - stateLabel s ^ 3) := by
        apply Finset.sum_congr rfl
        intro s _
        unfold productStart
        ring
      _ = 0 := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, state_moments.1, state_moments.2.2]
  have hmassEq : vectorTotal (encodeVector seed) = vectorTotal productStart :=
    (encodeVector_total seed).trans htotal.symm
  have hmomentEq : vectorMoment (encodeVector seed) = vectorMoment productStart :=
    (encodeVector_moment seed).trans hmoment.symm
  simp only [vectorTotal_apply, stateSum_chart, hr, hfree] at hmassEq
  rw [vectorMoment_apply, vectorMoment_apply,
    stateSum_chart (fun s => stateLabel s * encodeVector seed s),
    stateSum_chart (fun s => stateLabel s * productStart s)] at hmomentEq
  simp only [h0, h1, h9, hr, hfree] at hmomentEq
  have he₀ : encodeVector seed 0 = productStart 0 := by linarith
  have he₁ : encodeVector seed 1 = productStart 1 := by linarith
  funext s
  obtain ⟨s, rfl⟩ := channelIndex.surjective s
  rcases s with i | i
  · fin_cases i <;> first | exact he₀ | exact he₁ | exact hr
  · exact hfree i

def advanceLinear (P : Matrix (Fin 18) (Fin 18) ℚ) (ξ : PfaVector) :
    ProductVector →ₗ[ℚ] ProductVector :=
  ((Matrix.toLin' P).comp (LinearMap.fst ℚ PfaVector ℚ +
    LinearMap.pi fun i => ξ i • LinearMap.snd ℚ PfaVector ℚ)).prod 0

theorem advanceLinear_apply (P : Matrix (Fin 18) (Fin 18) ℚ) (ξ : PfaVector)
    (z : ProductVector) : advanceLinear P ξ z = insertStart P ξ z := by
  apply Prod.ext
  · have h : (LinearMap.pi fun i => ξ i • LinearMap.snd ℚ PfaVector ℚ) z = z.2 • ξ := by
      funext i
      simp [smul_eq_mul, mul_comm]
    change (Matrix.toLin' P) (z.1 + (LinearMap.pi fun i =>
      ξ i • LinearMap.snd ℚ PfaVector ℚ) z) = P *ᵥ (z.1 + z.2 • ξ)
    rw [h, Matrix.toLin'_apply]
  · rfl

def rawChannelMatrix (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2) :
    Matrix State State ℚ :=
  LinearMap.toMatrix'
    (encodeVector.comp ((advanceLinear (P i) ξ).comp (decodeVector.comp projectVector)))

theorem rawChannelMatrix_apply (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (j s : State) :
    rawChannelMatrix P ξ i j s = encodeVector
      (insertStart (P i) ξ (decodeVector (projectVector (fun t => if t = s then 1 else 0)))) j := by
  have h : (Pi.single s (1 : ℚ) : State → ℚ) = fun t => if t = s then 1 else 0 := by
    funext t
    by_cases ht : t = s
    · subst t
      simp
    · simp [Pi.single, Function.update, ht, Ne.symm ht]
  simp [rawChannelMatrix, LinearMap.toMatrix'_apply, advanceLinear_apply, h]

theorem rawChannelMatrix_mulVec (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (w : ChannelVector) :
    rawChannelMatrix P ξ i *ᵥ w =
      encodeVector (insertStart (P i) ξ (decodeVector (projectVector w))) := by
  simp [rawChannelMatrix, LinearMap.toMatrix'_mulVec, advanceLinear_apply]

/-- Fixed coefficients obtained by decoding a projected coordinate vector. -/
def readCoordinates (s : State) : ProductVector :=
  decodeVector (projectVector (fun t => if t = s then 1 else 0))

/-- Fixed coefficients for encoding a product vector whose extra coordinate is zero. -/
def writeCoordinates : Matrix State (Fin 18) ℚ :=
  LinearMap.toMatrix' (encodeVector.comp (LinearMap.inl ℚ PfaVector ℚ))

theorem rawChannelMatrix_formula (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (j s : State) :
    rawChannelMatrix P ξ i j s =
      ∑ k, writeCoordinates j k *
        (∑ l, P i k l * ((readCoordinates s).1 l + (readCoordinates s).2 * ξ l)) := by
  rw [rawChannelMatrix_apply]
  change encodeVector (insertStart (P i) ξ (readCoordinates s)) j = _
  have h (x : PfaVector) : encodeVector (x, 0) j = (writeCoordinates *ᵥ x) j :=
    (congrFun (LinearMap.toMatrix'_mulVec
      (encodeVector.comp (LinearMap.inl ℚ PfaVector ℚ)) x) j).symm
  rw [insertStart, h]
  simp [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

def rawEntrySquares (P : SourceMatrices) (ξ : PfaVector) : ℚ :=
  ∑ i : Fin 2, ∑ j : State, ∑ s : State, rawChannelMatrix P ξ i j s ^ 2

theorem rawEntrySquares_nonneg (P : SourceMatrices) (ξ : PfaVector) :
    0 ≤ rawEntrySquares P ξ := by
  unfold rawEntrySquares
  positivity

def channelScale (P : SourceMatrices) (ξ : PfaVector) : ℚ :=
  eps^4 / (1 + rawEntrySquares P ξ)

theorem channelScale_pos (P : SourceMatrices) (ξ : PfaVector) :
    0 < channelScale P ξ := by
  unfold channelScale
  apply div_pos
  · unfold eps
    positivity
  · linarith [rawEntrySquares_nonneg P ξ]

def toChannelMatrices (P : SourceMatrices) (ξ : PfaVector) : ChannelMatrices :=
  fun i => channelScale P ξ • rawChannelMatrix P ξ i

theorem toChannelMatrices_entry (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (j s : State) : |toChannelMatrices P ξ i j s| ≤ eps^4 := by
  let A := rawChannelMatrix P ξ
  have hsquare : A i j s ^ 2 ≤ rawEntrySquares P ξ := by
    have hs := Finset.single_le_sum (f := fun s' : State => A i j s' ^ 2)
      (fun s' (_ : s' ∈ Finset.univ) => sq_nonneg (A i j s')) (Finset.mem_univ s)
    have hj := Finset.single_le_sum (f := fun j' : State => ∑ s' : State, A i j' s' ^ 2)
      (fun j' (_ : j' ∈ Finset.univ) => Finset.sum_nonneg
        (fun s' _ => sq_nonneg (A i j' s'))) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun i' : Fin 2 =>
      ∑ j' : State, ∑ s' : State, A i' j' s' ^ 2) (fun i' (_ : i' ∈ Finset.univ) =>
        Finset.sum_nonneg (fun j' _ => Finset.sum_nonneg
          (fun s' _ => sq_nonneg (A i' j' s')))) (Finset.mem_univ i)
    calc
      A i j s ^ 2 ≤ ∑ s', A i j s' ^ 2 := hs
      _ ≤ ∑ j', ∑ s', A i j' s' ^ 2 := hj
      _ ≤ rawEntrySquares P ξ := hi
  have ha : |A i j s| ≤ 1 + A i j s ^ 2 := by
    have h := sq_nonneg (|A i j s| - 1/2)
    have hw : |A i j s| ^ 2 = A i j s ^ 2 := sq_abs _
    nlinarith
  have hd : 0 < 1 + rawEntrySquares P ξ := by
    linarith [rawEntrySquares_nonneg P ξ]
  change |channelScale P ξ * A i j s| ≤ eps^4
  rw [abs_mul, abs_of_pos (channelScale_pos P ξ)]
  calc
    channelScale P ξ * |A i j s| ≤ channelScale P ξ * (1 + rawEntrySquares P ξ) :=
      mul_le_mul_of_nonneg_left (by linarith) (channelScale_pos P ξ).le
    _ = eps^4 := div_mul_cancel₀ _ (ne_of_gt hd)

theorem toChannelMatrices_mulVec (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (w : ChannelVector) :
    toChannelMatrices P ξ i *ᵥ w = channelScale P ξ •
      encodeVector (insertStart (P i) ξ (decodeVector (projectVector w))) := by
  rw [toChannelMatrices, Matrix.smul_mulVec, rawChannelMatrix_mulVec]

theorem toChannelMatrices_row (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (t : State) : ∑ s, toChannelMatrices P ξ i t s = 0 := by
  have h := congrFun (toChannelMatrices_mulVec P ξ i (fun _ => 1)) t
  have hz : encodeVector ((0, 0) : ProductVector) = 0 := encodeVector.map_zero
  simpa [Matrix.mulVec, dotProduct, insertStart, hz] using h

theorem toChannelMatrices_col (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (s : State) : ∑ t, toChannelMatrices P ξ i t s = 0 := by
  change (∑ t, channelScale P ξ * rawChannelMatrix P ξ i t s) = 0
  simp only [rawChannelMatrix_apply, ← Finset.mul_sum, ← vectorTotal_apply,
    encodeVector_total, mul_zero]

theorem toChannelMatrices_leftLabel (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (s : State) : ∑ t, stateLabel t * toChannelMatrices P ξ i t s = 0 := by
  change (∑ t, stateLabel t * (channelScale P ξ * rawChannelMatrix P ξ i t s)) = 0
  simp only [mul_left_comm (stateLabel _) (channelScale P ξ), rawChannelMatrix_apply,
    ← Finset.mul_sum, ← vectorMoment_apply, encodeVector_moment, mul_zero]

theorem toChannelMatrices_rightLabel (P : SourceMatrices) (ξ : PfaVector) (i : Fin 2)
    (t : State) : (toChannelMatrices P ξ i *ᵥ stateLabel) t = 0 := by
  have h := congrFun (toChannelMatrices_mulVec P ξ i stateLabel) t
  have hz : encodeVector ((0, 0) : ProductVector) = 0 := encodeVector.map_zero
  simpa [insertStart, hz] using h

def runChannelMatrix (B : ChannelMatrices) (w : List (Fin 2)) (x : ChannelVector) :
    ChannelVector := w.foldl (fun x i => B i *ᵥ x) x

theorem runChannelMatrix_smul (B : ChannelMatrices) (w : List (Fin 2))
    (c : ℚ) (x : ChannelVector) :
    runChannelMatrix B w (c • x) = c • runChannelMatrix B w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change runChannelMatrix B w (B i *ᵥ (c • x)) = c • runChannelMatrix B w (B i *ᵥ x)
    rw [Matrix.mulVec_smul, ih]

theorem runChannelMatrix_encode (P : SourceMatrices) (ξ : PfaVector)
    (w : List (Fin 2)) (z : ProductVector) :
    runChannelMatrix (toChannelMatrices P ξ) w (encodeVector z) =
      channelScale P ξ ^ w.length • encodeVector (runProduct P ξ w z) := by
  induction w generalizing z with
  | nil => simp [runChannelMatrix, runProduct]
  | cons i w ih =>
    change runChannelMatrix (toChannelMatrices P ξ) w
      (toChannelMatrices P ξ i *ᵥ encodeVector z) =
        channelScale P ξ ^ (w.length+1) • encodeVector (runProduct P ξ w (insertStart (P i) ξ z))
    rw [toChannelMatrices_mulVec, projectVector_encode, decodeVector_encode,
      runChannelMatrix_smul, ih, pow_succ, smul_smul, mul_comm]

theorem channelWord_negative_iff (P : SourceMatrices)
    (hcol : ∀ i j, ∑ k, P i k j = 1) (ξ : PfaVector) (hξ : ∑ k, ξ k = 1)
    (w : List (Fin 2)) :
    runChannelMatrix (toChannelMatrices P ξ) w productStart 9 < 0 ↔
      w ≠ [] ∧ 1/18 < runPfa P w ξ 0 := by
  rw [← encodeVector_seed, runChannelMatrix_encode]
  simp only [Pi.smul_apply, smul_eq_mul, encodeVector_readout, encodeReadout_apply]
  have hscale : 0 < channelScale P ξ ^ w.length := pow_pos (channelScale_pos P ξ) _
  rw [mul_neg_iff]
  simpa [hscale, not_lt_of_ge hscale.le] using readout_pos_iff P hcol ξ hξ w

def inputIndex : Fin 23 ≃ Input :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finTwoEquiv (Equiv.refl State))

abbrev ChannelKernelCode := Fin 23 → State → Output → ℚ

/-- Exact rational transition probabilities listed using finite index types. -/
def channelKernelCode (B : ChannelMatrices) : ChannelKernelCode :=
  fun i s y => transition B (inputIndex i) s y

@[simp] theorem channelKernelCode_apply (B : ChannelMatrices) (x : Input)
    (s : State) (y : Output) :
    channelKernelCode B (inputIndex.symm x) s y = transition B x s y := by
  simp [channelKernelCode]

def firstMatrixCoefficient : Output → ℚ := ![1,0,0,0,-1/4,-1/4]
def secondMatrixCoefficient : Output → ℚ := ![0,1,0,0,-3/4,-3/4]

theorem transition_affine (B : ChannelMatrices) (j s : State) (y : Output) :
    transition B (.inr j) s y =
      transition (fun _ => 0) (.inr j) s y + (Q y * firstMatrixCoefficient y) * B 0 j s +
        (Q y * secondMatrixCoefficient y) * B 1 j s := by
  fin_cases y <;>
    norm_num [transition, integerRatios, firstMatrixCoefficient, secondMatrixCoefficient,
      Q] <;> ring

end FeedbackGain
