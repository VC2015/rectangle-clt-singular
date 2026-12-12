import SharpV9.Uniform
import RectangleCLTCompanion.SplitV4.SeededInterpolation
import RectangleCLTCompanion.SplitV4.SeededGaussianSplit

/-! Appendix H, Step 1. Integrate over the seed last. The inner expectation
uses the v1 law with no seed and a deterministic family of offsets. -/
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

def relocate (s : FaceSmoother p) (z : Vector p) : FaceSmoother p where
  faces := s.faces
  offsets f := s.offsets f - FaceSmoother.normalDot f z
  bandwidth := s.bandwidth
  bandwidth_pos := s.bandwidth_pos

theorem relocate_F (s : FaceSmoother p) (z y : Vector p) :
    (relocate s z).F y = s.F (z+y) := by
  have hscore (f : Face p) : (relocate s z).faceScore f y = s.faceScore f (z+y) := by
    simp only [FaceSmoother.faceScore, relocate, FaceSmoother.normalDot_add]
    ring
  simp only [FaceSmoother.F, FaceWeights.F, FaceWeights.T, FaceSmoother.weights, hscore]
  rfl

def fixedPath (s : FaceSmoother p) (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :=
  ∫ y, s.F y ∂interpolationLaw μ ξ A t

theorem fixedPath_selector (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p)
    (A : Matrix (Fin p) (Fin p) ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    fixedPath s μ ξ A t = s.selectorHeatExpectation μ ξ A 0 t := by
  simpa only [fixedPath,zero_add] using
    s.integral_interpolationLaw_translate_eq_selectorHeatExpectation μ ξ hξ A 0 ht.1 ht.2

theorem fixed_integrable (s : FaceSmoother p) (ν ρ : Measure (Vector p))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    Integrable (fun z : Vector p × Vector p => s.F (z.1 + z.2)) (ν.prod ρ) := by
  exact (integrable_const (1:ℝ)).mono'
    (s.continuous_F.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun _ => s.norm_F_le_one _)

theorem seed_disintegration (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p)
    (A : Matrix (Fin p) (Fin p) ℝ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    let f := seededRescaledSmoother s ε hε
    let ν := gaussianLaw (Real.sqrt ε • A)
    Integrable (fun z => fixedPath (relocate f z) μ ξ A t) ν ∧
    normalizedSeededExpectation s μ ξ A ε t =
      ∫ z, fixedPath (relocate f z) μ ξ A t ∂ν := by
  letI := interpolationLaw_isProbability μ ξ hξ A t ht.1 ht.2
  let f := seededRescaledSmoother s ε hε
  let ν := gaussianLaw (Real.sqrt ε • A)
  have hi := fixed_integrable f ν (interpolationLaw μ ξ A t)
  dsimp only [fixedPath]
  simp_rw [relocate_F]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [normalizedSeededExpectation, integral_normalizedSeeded_test s μ ξ A hε t,
    seededInterpolationLaw,Measure.conv,integral_map (measurable_fst.add measurable_snd).aemeasurable
      f.continuous_F.aestronglyMeasurable]
  exact integral_prod _ hi

theorem interpolation_is_split (hξ : ∀ i, Measurable (ξ i))
    (A : Matrix (Fin p) (Fin p) ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    interpolationLaw μ ξ A t = seededSplitBaseDistribution μ ξ A 0 t t := by
  letI := bernoulliArrayLaw_isProbability μ ξ hξ t ht.1 ht.2
  rw [interpolationLaw_eq_conv_arraySum μ ξ hξ A ht.1 ht.2, seededSplitBaseDistribution_eq_conv]
  simp only [zero_add,seededSplitGaussianScale,add_self_div_two]

theorem fixed_concentration (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    IntrinsicRectangleConcentration (interpolationLaw μ ξ A t)
      intrinsicBoundaryConstant δ (intrinsicBoundaryCoefficient μ ξ A) := by
  rw [interpolation_is_split h.measurable A ht]
  exact intrinsicRectangleConcentration_seededSplitBase h hp hu A hA 0 ht.1 ht.1 ht.2

/-- A uniform estimate at fixed offsets survives the final integration over
the Gaussian seed. All time endpoints may include zero. -/
theorem unseed (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p)
    (A : Matrix (Fin p) (Fin p) ℝ) {ε w E : ℝ} (hε : 0 ≤ ε)
    (fixed : ∀ z, OuterIncrements (fixedPath (relocate (seededRescaledSmoother s ε hε) z) μ ξ A)
      s.bandwidth w E) :
    OuterIncrements (normalizedSeededExpectation s μ ξ A ε) s.bandwidth w E := by
  intro b c hb hbc hc branch
  obtain ⟨hi,he⟩ := seed_disintegration (μ:=μ) hξ s A hε (t:=b) ⟨hb,by linarith⟩
  obtain ⟨hj,hf⟩ := seed_disintegration (μ:=μ) hξ s A hε (t:=c) ⟨by linarith,by linarith⟩
  rw [he,hf,← integral_sub hj hi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have ha := integral_mono_ae (hj.sub hi).norm (integrable_const E)
    (ae_of_all _ fun z => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using fixed z b c hb hbc hc branch)
  simpa only [Pi.sub_apply,integral_const, measureReal_univ_eq_one,one_smul] using ha
end SharpV9
