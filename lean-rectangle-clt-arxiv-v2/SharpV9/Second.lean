import SharpV9.Upper

/-! For the drift identity the time scaling enters twice, once in the
sum and once in the displacement. Their product with the retention
probability is exactly 1-t. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix

theorem pointwise_drift (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {t : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2))
    {V : Faces p → Faces p} {P K : Faces p → Matrix (Face p) (Face p) ℝ}
    (hs : DriftUpper V P K δ) {C : ℝ} (hw : GoodRows (pullRows s t V) C)
    (m : Kane.Cube n) (ω : Ω) (hω : ∀ i, ‖ξ i ω‖ ≤ δ) (v : ℝ) :
    let a := thinningScale t
    let q := thinningProbability t
    let z := maskObservationSum ξ m ω
    (∑ i, copied μ ξ m i (driftChange q (pullRows s t V)) (ω,v)) ≤
      (q*a*2)*maskCost s A P t z v + (-(q*a)/2)*maskCost s A K t z v := by
  intro a q z
  let x := maskInput s t z v
  let f (i : Fin n) := driftChange q (pullRows s t V)
    (maskObservationSum ξ (Function.update m i false) ω) v
  have hc (i) : Continuous (f i) :=
    row_section (F:=driftChange q (pullRows s t V)) (driftChange_continuous hw q)
      (maskObservationSum ξ (Function.update m i false) ω) v
  refine copied_linear h A hA (P x) (K x) (q*a*2) (-(q*a)/2) f hc ?_
  intro i u hu
  have h0 : ‖if m i then ξ i ω else 0‖ ≤ δ := by
    split
    · exact hω i
    · simpa using h.delta_nonneg
  unfold x z
  rw [maskObservationSum_eq_leaveOne_add ξ m i ω]
  exact drift_upper_row s hm hs _ _ hu h0

theorem drift_on_mask (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {t : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2))
    {V : Faces p → Faces p} {P K : Faces p → Matrix (Face p) (Face p) ℝ}
    (hs : DriftUpper V P K δ) {C : ℝ} (hw : GoodRows (pullRows s t V) C)
    (hP : ∀ i j, Continuous (fun x => P x i j)) (hK : ∀ i j, Continuous (fun x => K x i j))
    (m : Kane.Cube n) :
    let a := thinningScale t
    let q := thinningProbability t
    (∑ i, driftTerm μ ξ (pullRows s t V) q i m) ≤
      (q*a*2)*maskMean μ ξ m (maskCost s A P) t +
      (-(q*a)/2)*maskMean μ ξ m (maskCost s A K) t := by
  intro a q
  have hi (i) := copied_integrable h m i (F:=driftChange q (pullRows s t V))
    (driftChange_continuous hw q)
  have hp := mask_integrable h m (g:=maskCost s A P) (maskCost_continuous s A P hP) t
  have hk := mask_integrable h m (g:=maskCost s A K) (maskCost_continuous s A K hK) t
  unfold driftTerm maskMean
  rw [←integral_finset_sum _ (fun i _ => hi i),←integral_const_mul,←integral_const_mul,
    ←integral_add (hp.const_mul (q*a*2)) (hk.const_mul (-(q*a)/2))]
  apply integral_mono_ae (integrable_finset_sum _ (fun i _ => hi i))
    ((hp.const_mul _).add (hk.const_mul _))
  have ha : ∀ᵐ ω ∂μ, ∀ i, ‖ξ i ω‖ ≤ δ := ae_all_iff.mpr h.bounded
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=unitShift)).ae ha] with r hr
  exact pointwise_drift h s A hA hm hs hw m r.1 hr r.2

def meanDrift (μ : Measure Ω) (ξ : Fin n → Ω → Vector p) (s : FaceSmoother p)
    (t : ℝ) (V : Faces p → Faces p) :=
  thinningScale t * ∑ m, Kane.maskWeight (thinningProbability t) m *
    driftMean μ ξ (pullRows s t V) m

theorem scaled_drift {t d e k : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2))
    (h : d ≤ (thinningProbability t*thinningScale t*2)*e +
      (-(thinningProbability t*thinningScale t)/2)*k) :
    k ≤ 4*e + 4*|thinningScale t*d| := by
  have ha : 0 < 1+t := by linarith [hm.1]
  have he : thinningProbability t*thinningScale t*thinningScale t = 1-t := by
    unfold thinningProbability thinningScale
    field_simp
    ring
  have hs : 0 < thinningScale t := ha
  have ht : 0 < 1-t := by linarith [hm.2]
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left h hs.le,
    congrArg (fun r => r*e) he,congrArg (fun r => r*k) he,
    neg_le_abs (thinningScale t*d),
    mul_le_mul_of_nonneg_right hm.2 (abs_nonneg (thinningScale t*d))]

theorem drift_estimate (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {t : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2))
    {V : Faces p → Faces p} {P K : Faces p → Matrix (Face p) (Face p) ℝ}
    (hs : DriftUpper V P K δ) {C : ℝ} (hw : GoodRows (pullRows s t V) C)
    (hP : ∀ i j, Continuous (fun x => P x i j)) (hK : ∀ i j, Continuous (fun x => K x i j)) :
    selectorValue μ ξ (maskCost s A K) t ≤
      4*selectorValue μ ξ (maskCost s A P) t + 4*|meanDrift μ ξ s t V| := by
  unfold meanDrift
  apply scaled_drift hm
  rw [drift_copy h hw, Finset.sum_comm]
  unfold selectorValue
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [←Finset.mul_sum]
  have hh := Kane.maskWeight_nonneg
    (thinningProbability_nonneg (show t ≤ 1 by linarith [hm.2]))
    (thinningProbability_le_one hm.1) m
  exact (mul_le_mul_of_nonneg_left (drift_on_mask h s A hA hm hs hw hP hK m) hh).trans
    (le_of_eq (by ring))

end SharpV9
