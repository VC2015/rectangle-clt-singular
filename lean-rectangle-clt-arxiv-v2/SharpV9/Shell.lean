import SharpV9.Group

/-! H.1, Step 2. Work directly with signed coordinate faces in p
dimensions. The inner boundary is closed for the original event. -/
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

def closedShell (s : FaceSmoother p) (w : ℝ) : Set (Vector p) :=
  {x | (∀ f ∈ s.faces, s.faceScore f x ≤ w) ∧ ∃ f ∈ s.faces, 0 ≤ s.faceScore f x}

def rescaleOffsets (s : FaceSmoother p) (d : Vector p) : FaceSmoother p where
  faces := s.faces
  bandwidth := s.bandwidth
  bandwidth_pos := s.bandwidth_pos
  offsets f := (d f.1)⁻¹ * s.offsets f

theorem rescale_score (s : FaceSmoother p) (d x : Vector p) (f : Face p) :
    (rescaleOffsets s d).faceScore f (diagonalScale (fun j => (d j)⁻¹) x) =
      (d f.1)⁻¹ * s.faceScore f x := by
  cases hf : f.2 <;>
    simp [FaceSmoother.faceScore,normalDot,rescaleOffsets,diagonalScale,hf,mul_sub]

theorem rescale_shell (s : FaceSmoother p) (d : Vector p) (hd : ∀ j, 1/3 ≤ d j)
    {w : ℝ} (hw : 0 < w) {x : Vector p} (hx : x ∈ closedShell s w) :
    diagonalScale (fun j => (d j)⁻¹) x ∈ (rescaleOffsets s d).boundaryLayer (3*w) := by
  let y := diagonalScale (fun j => (d j)⁻¹) x
  have hp (j) : 0 < d j := by linarith [hd j]
  have hi (j) : (d j)⁻¹ ≤ 3 := (inv_le_iff_one_le_mul₀ (hp j)).mpr (by linarith [hd j])
  constructor
  · intro f hf
    apply sub_le_iff_le_add'.mp
    change (rescaleOffsets s d).faceScore f y ≤ 3*w
    rw [rescale_score]
    exact (mul_le_mul_of_nonneg_left (hx.1 f hf) (inv_pos.mpr (hp _)).le).trans
      (mul_le_mul_of_nonneg_right (hi _) hw.le)
  · intro h
    obtain ⟨f,hf,h0⟩ := hx.2
    have he : (rescaleOffsets s d).faceScore f y ≤ -(3*w) := sub_le_iff_le_add'.mpr (h f hf)
    rw [rescale_score] at he
    linarith [mul_nonneg (inv_pos.mpr (hp f.1)).le h0]

theorem scaled_width (h : BoundedIndependentHypotheses μ ξ δ)
    (d : Vector p) (hd : ∀ j, 1/3 ≤ d j) :
    (∫ ω, ‖sumVector (standardizedRows ξ d) ω‖ ∂μ) ≤ 3*∫ ω, ‖sumVector ξ ω‖ ∂μ := by
  rw [sumVector_standardizedRows,← integral_const_mul]
  have hi : Integrable (sumVector ξ) μ := integrable_finset_sum _ fun i _ =>
    (integrable_const δ).mono' (h.measurable i).aestronglyMeasurable (h.bounded i)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.norm.const_mul 3)
  apply ae_of_all
  intro ω
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (norm_nonneg _))).mpr
  intro j
  have hj : 0 < d j := by linarith [hd j]
  change ‖(d j)⁻¹ * sumVector ξ ω j‖ ≤ 3*‖sumVector ξ ω‖
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj)]
  exact mul_le_mul ((inv_le_iff_one_le_mul₀ hj).mpr (by linarith [hd j]))
    (norm_le_pi_norm _ _) (norm_nonneg _) (by norm_num)

theorem shell_standardized (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hv : ∀ j, 1/6 ≤ covariance μ (sumVector ξ) j j)
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p) {w : ℝ} (hw : 0 < w) :
    μ.real {ω | sumVector ξ ω ∈ closedShell s w} ≤
      9*intrinsicBoundaryConstant*intrinsicBoundaryCoefficient μ ξ A*(w+δ) := by
  let d : Vector p := fun j => Real.sqrt (covariance μ (sumVector ξ) j j)
  have hd (j) : 1/3 ≤ d j := (Real.le_sqrt (by norm_num)
    (by linarith [hv j] : 0 ≤ covariance μ (sumVector ξ) j j)).mpr (by linarith [hv j])
  have hd0 (j) : 0 < d j := by linarith [hd j]
  have hr : BoundedIndependentHypotheses μ (standardizedRows ξ d) (3*δ) := by
    apply boundedIndependent_diagonalScale h _ (by norm_num : (0:ℝ) ≤ 3)
    intro j
    rw [abs_of_pos (inv_pos.mpr (hd0 j))]
    exact (inv_le_iff_one_le_mul₀ (hd0 j)).mpr (by linarith [hd j])
  have hu (j) : covariance μ (sumVector (standardizedRows ξ d)) j j = 1 := by
    rw [sumVector_standardizedRows]
    exact covariance_standardize_diagonal μ _ d (fun k => (hd0 k).ne')
      (fun k => (Real.sq_sqrt (by linarith [hv k])).symm) j
  have hbound := intrinsicRectangleConcentration_bounded_endpoint hr hp hu A
    (rescaleOffsets s d) 0 (3*w) (by positivity)
  simp only [add_zero] at hbound
  change (μ.map (sumVector (standardizedRows ξ d))).real ((rescaleOffsets s d).boundaryLayer (3*w)) ≤ _ at hbound
  rw [Measure.real,Measure.map_apply hr.measurable_sum (measurableSet_boundaryLayer _ _)] at hbound
  have hκ : intrinsicBoundaryCoefficient μ (standardizedRows ξ d) A ≤
      3*intrinsicBoundaryCoefficient μ ξ A := by
    unfold intrinsicBoundaryCoefficient
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    apply min_le_min
    · linarith [Real.sqrt_nonneg (dimensionLog p)]
    · have h1 := scaled_width h d hd
      have h2 := gaussianMaximumMean_nonneg A
      rw [max_def]
      split <;> linarith [le_max_left (∫ ω, ‖sumVector ξ ω‖ ∂μ) (gaussianMaximumMean A),
        le_max_right (∫ ω, ‖sumVector ξ ω‖ ∂μ) (gaussianMaximumMean A)]
  refine le_trans ?_ (hbound.trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    rw [mem_preimage,sumVector_standardizedRows]
    exact rescale_shell s d hd hw hω
  · have h0 := intrinsicBoundaryConstant_pos
    have hδ := h.delta_nonneg
    linarith only [mul_le_mul_of_nonneg_left hκ
      (show 0 ≤ intrinsicBoundaryConstant * (3*w+3*δ) by positivity)]

theorem group_shell (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) (b : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p) {w : ℝ} (hw : 0 < w) :
    (bernoulliArrayLaw μ ξ t).real {a | sumVector (groupRows p g b) a ∈ closedShell s w} ≤
      36*intrinsicBoundaryConstant*intrinsicBoundaryCoefficient μ ξ A*(w+δ) := by
  let ν := bernoulliArrayLaw μ ξ t
  let Y := groupRows p g b
  letI : IsProbabilityMeasure ν :=
    bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 (by linarith [ht.2])
  have hκ : intrinsicBoundaryCoefficient ν Y A ≤ 2*intrinsicBoundaryCoefficient μ ξ A := by
    unfold intrinsicBoundaryCoefficient
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply min_le_min
    · linarith [Real.sqrt_nonneg (dimensionLog p)]
    · have hh : (∫ ω, ‖sumVector Y ω‖ ∂ν) ≤ 2*∫ ω, ‖sumVector ξ ω‖ ∂μ := group_width h g b ht
      have h2 := gaussianMaximumMean_nonneg A
      rw [max_def]
      split <;> linarith [le_max_left (∫ ω, ‖sumVector ξ ω‖ ∂μ) (gaussianMaximumMean A),
        le_max_right (∫ ω, ‖sumVector ξ ω‖ ∂μ) (gaussianMaximumMean A)]
  apply (shell_standardized (group_hyp h g b ht) hp (fun j => (group_variance h hg b ht j).1)
    A s hw).trans
  have h0 := intrinsicBoundaryConstant_pos
  have hδ := h.delta_nonneg
  have hk := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  have hsmall := mul_le_mul_of_nonneg_left hκ (show 0 ≤ 9*intrinsicBoundaryConstant*(w+2*δ) by positivity)
  linarith only [hsmall,show 0 ≤ intrinsicBoundaryConstant*intrinsicBoundaryCoefficient μ ξ A*w by positivity]
end SharpV9
