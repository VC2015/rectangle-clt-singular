import SharpV9.FixedDrift

/-! Transport the drift in the assessed residual to the joint law
of the two group totals. Its growth is linear in the retained sum. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 300000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix

def driftDot (v y : Faces p) := ∑ i, y i * v i

theorem driftDot_cont : Continuous (fun q : Faces p × Faces p => driftDot q.1 q.2) := by
  unfold driftDot
  fun_prop

def driftScalar (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (v z : Vector p) (a : ℝ) :=
  driftDot (signs v) (driftField s A hb ht hd t (faceInput s z (shiftWidth s) a))

theorem driftScalar_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    Continuous (fun r : Vector p × Vector p × ℝ => driftScalar s A hb ht hd t r.1 r.2.1 r.2.2) := by
  have hh := compose_time (f:=fun t => totalGradient s.bandwidth (noise A t))
    (totalGradient_continuous A s.bandwidth_pos) (joint_solution A s.bandwidth_pos hb ht hd)
  have hf := freeze_time (driftField s A hb ht hd) hh t
  have h1 : Continuous (fun r : Vector p × Vector p × ℝ => signs r.1) :=
    signs_continuous.comp continuous_fst
  have h2 : Continuous (fun r : Vector p × Vector p × ℝ =>
      driftField s A hb ht hd t (faceInput s r.2.1 (shiftWidth s) r.2.2)) :=
    hf.comp ((input_continuous s).comp continuous_snd)
  exact driftDot_cont.comp (h1.prodMk h2)

theorem driftScalar_bound (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (v z : Vector p) (a : ℝ) :
    ‖driftScalar s A hb ht hd t v z a‖ ≤ 3/s.bandwidth^2 * ‖v‖ := by
  have hl := s.bandwidth_pos
  rw [Real.norm_eq_abs]
  apply (totalGradient_bound (noise A t) hl
    (solvedAt A hl hb ht hd t (faceInput s z (shiftWidth s) a)) (signs v)).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (signs_norm v) (by norm_num : (0:ℝ) ≤ 3)) hl.le)
    (by positivity : 0 ≤ 1/s.bandwidth)).trans
  exact le_of_eq (by ring)

def driftShift (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (v z : Vector p) :=
  ∫ a, driftScalar s A hb ht hd t v z a ∂unitShift

theorem driftShift_measurable (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    Measurable (fun r : Vector p × Vector p => driftShift s A hb ht hd t r.1 r.2) := by
  have hm : Measurable (fun q : (Vector p × Vector p) × ℝ => (q.1.1,q.1.2,q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hh := (driftScalar_continuous s A hb ht hd t).measurable.comp hm
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem driftShift_bound (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (v z : Vector p) :
    ‖driftShift s A hb ht hd t v z‖ ≤ 3/s.bandwidth^2 * ‖v‖ :=
  (norm_integral_le_of_norm_le_const (μ:=unitShift)
    (f:=driftScalar s A hb ht hd t v z)
    (ae_of_all _ (driftScalar_bound s A hb ht hd t v z))).trans (by simp)

theorem raw_linear (h : BoundedIndependentHypotheses μ ξ δ) {t : ℝ}
    (hm : t ∈ Icc (0:ℝ) 1) {f : Vector p → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ z, ‖f z‖ ≤ C*‖z‖) :
    (∫ x, f x ∂rawLaw μ ξ t) =
      ∑ m, Kane.maskWeight (thinningProbability t) m *
        ∫ ω, f (thinningScale t • maskObservationSum ξ m ω) ∂μ := by
  rw [rawLaw,integral_map (measurable_arraySum p n).aemeasurable hf.aestronglyMeasurable]
  apply integral_bernoulliArrayLaw_comp_arraySum_eq_sum μ ξ h.measurable hm.1 hm.2 f hf
  intro m
  have hg := hf.comp (measurable_arraySum p n)
  apply (integrable_map_measure hg.aestronglyMeasurable
    (measurable_retainedArray ξ h.measurable t m).aemeasurable).mpr
  apply (integrable_const (C*(‖thinningScale t‖*(n*δ)))).mono'
    (hg.comp (measurable_retainedArray ξ h.measurable t m)).aestronglyMeasurable
  filter_upwards [maskObservationSum_bounded μ ξ h.delta_nonneg h.bounded m] with ω hω
  apply (hbd (arraySum (retainedArray ξ t m ω))).trans
  rw [arraySum_retainedArray_eq_maskObservationSum,norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω (norm_nonneg _)) hC

end SharpV9
