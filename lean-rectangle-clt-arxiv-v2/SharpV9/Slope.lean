import SharpV9.SelectorDiff
import RectangleCLT.BernoulliAggregate

/-! The direction in the amplitude derivative is the sum of the
retained observations. We separate its summands and center each
one at the same point with that observation removed. -/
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

open FaceSmoother

def rowSlope (W : Vector p → ℝ → Faces p) (z : Vector p) (v : ℝ) (u : Vector p) :=
  ∑ j, W z v j * signs u j

def rowMean (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (W : Vector p → ℝ → Faces p) (i : Fin n) (m : Kane.Cube n) :=
  ∫ q, rowSlope W (maskObservationSum ξ m q.1) q.2 (ξ i q.1) ∂μ.prod unitShift

def GoodRows (W : Vector p → ℝ → Faces p) (C : ℝ) : Prop :=
  Continuous (fun q : Vector p × ℝ => W q.1 q.2) ∧ 0 ≤ C ∧
    ∀ z v u, ‖rowSlope W z v u‖ ≤ C*‖u‖

theorem slope_continuous {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C) :
    Continuous (fun q : Vector p × ℝ × Vector p => rowSlope W q.1 q.2.1 q.2.2) := by
  unfold rowSlope
  apply continuous_finset_sum
  intro j _
  exact ((continuous_apply j).comp (hw.1.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd)))).mul
    ((continuous_normalDot j).comp (continuous_snd.comp continuous_snd))

theorem slope_integrable (h : BoundedIndependentHypotheses μ ξ δ)
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C)
    (i : Fin n) (m : Kane.Cube n) :
    Integrable (fun q => rowSlope W (maskObservationSum ξ m q.1) q.2 (ξ i q.1))
      (μ.prod unitShift) := by
  have hm := (measurable_maskObservationSum ξ h.measurable m)
  refine (integrable_const (C*δ)).mono'
    ((slope_continuous hw).measurable.comp ((hm.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((h.measurable i).comp measurable_fst)))).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=unitShift)).ae (h.bounded i)] with q hq
  exact (hw.2.2 _ _ _).trans (mul_le_mul_of_nonneg_left hq hw.2.1)

omit [MeasurableSpace Ω] in
theorem signs_mask (ξ : Fin n → Ω → Vector p) (m : Kane.Cube n) (ω : Ω) (j : Face p) :
    signs (maskObservationSum ξ m ω) j = ∑ i, if m i then signs (ξ i ω) j else 0 := by
  cases hj : j.2 <;> simp [signs,normalDot,hj,maskObservationSum,Finset.sum_apply,
    apply_ite,ite_apply,Finset.sum_neg_distrib]
  simp [← Finset.sum_neg_distrib,apply_ite]

omit [MeasurableSpace Ω] in
theorem slope_mask (W : Vector p → ℝ → Faces p) (z : Vector p) (v : ℝ)
    (ξ : Fin n → Ω → Vector p) (m : Kane.Cube n) (ω : Ω) :
    rowSlope W z v (maskObservationSum ξ m ω) =
      ∑ i, if m i then rowSlope W z v (ξ i ω) else 0 := by
  unfold rowSlope
  simp_rw [signs_mask,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : m i <;> simp [hi]

theorem row_center (h : BoundedIndependentHypotheses μ ξ δ)
    (i : Fin n) (z : Faces p) : (∫ ω, ∑ j, z j * signs (ξ i ω) j ∂μ) = 0 := by
  have hm (j : Face p) : Integrable (fun ω => signs (ξ i ω) j) μ := by
    refine (integrable_const δ).mono'
      ((continuous_normalDot j).measurable.comp (h.measurable i)).aestronglyMeasurable ?_
    filter_upwards [h.bounded i] with ω hω
    exact ((norm_le_pi_norm (signs (ξ i ω)) j).trans (signs_norm _)).trans hω
  rw [integral_finset_sum _ (fun j _ => (hm j).const_mul (z j))]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_const_mul]
  cases hj : j.2 <;> simp [signs,normalDot,hj,integral_neg,h.centered]

theorem disabled_zero (h : BoundedIndependentHypotheses μ ξ δ)
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C)
    (i : Fin n) (m : Kane.Cube n) :
    rowMean μ ξ W i (Function.update m i false) = 0 := by
  let V := maskObservationSum ξ (Function.update m i false)
  have hm : Measurable V := measurable_maskObservationSum ξ h.measurable _
  have h0 (v : ℝ) : (∫ ω, rowSlope W (V ω) v (ξ i ω) ∂μ) = 0 := by
    let f := fun q : Vector p × Vector p => rowSlope W q.2 v q.1
    have hf : Measurable f := (slope_continuous hw).measurable.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
    have hi : Integrable f ((μ.map (ξ i)).prod (μ.map V)) :=
      integrable_pair_of_bounded_first μ _ _ (h.measurable i) hm (h.bounded i) f hf
        (C:=C*δ) (fun u _ hu => (hw.2.2 _ _ u).trans (mul_le_mul_of_nonneg_left hu hw.2.1))
    have he := integral_indep_pair_eq_double μ _ _ (h.measurable i) hm
      (indepFun_maskObservationSum_leaveOne μ ξ h.measurable h.independent m i) f hf hi
    apply he.trans
    have hinner (ω : Ω) : (∫ u, f (ξ i u,V ω) ∂μ) = 0 := row_center h i (W (V ω) v)
    simp only [hinner,integral_zero]
  rw [rowMean,integral_prod_symm _ (slope_integrable h hw i (Function.update m i false))]
  change (∫ v, ∫ ω, rowSlope W (V ω) v (ξ i ω) ∂μ ∂unitShift) = 0
  simp only [h0,integral_zero]
end SharpV9
