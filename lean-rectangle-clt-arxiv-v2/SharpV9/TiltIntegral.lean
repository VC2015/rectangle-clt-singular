import SharpV9.TiltVariational

/-! A compact test changes the bounded zero-test integrand only on its
support. This gives integrability before proving the variational equality. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

open scoped ContDiff

theorem core_smooth (f : TestCore p) (i : Fin p) :
    ContDiff ℝ ∞ (fun z => coreGrad f z i) :=
  (f.property.1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem tilt_continuous (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ)
    (x v : Faces p) (i : Face p) (f : TestCore p) :
    Continuous (tiltIntegrand A ℓ t x v i f) := by
  have hg : Continuous (coreGrad f) := continuous_pi fun i => (core_smooth f i).continuous
  have hp : Continuous (corePenalty f) := by
    apply continuous_finset_sum
    intro k _
    apply Continuous.add ((core_smooth f k).continuous.pow _)
    apply continuous_finset_sum
    intro j _
    exact (((core_smooth f k).continuous_fderiv (by simp)).clm_apply continuous_const).pow _
  have hs := scoreNoise_cont A t x
  have hw := weight_continuous ℓ i
  have hf := logistic_continuous (p:=p) ℓ
  have hu : Continuous (fun g => v + Real.sqrt t • (factor A *ᵥ coreGrad f g)) :=
    continuous_const.add (continuous_const.smul (continuous_const.matrix_mulVec hg))
  unfold tiltIntegrand shareCov meanShift share
  fun_prop

theorem tilt_integrable (A : Matrix (Fin p) (Fin p) ℝ) (hl : 0 < ℓ) (t : ℝ)
    (x v : Faces p) (i : Face p) (f : TestCore p) :
    Integrable (tiltIntegrand A ℓ t x v i f) (standardGaussian p) := by
  have h := tilt_continuous A ℓ t x v i f
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport f.val) from f.property.2).exists_bound_of_continuousOn
    h.continuousOn
  refine (integrable_const (max C (1/ℓ*(2/ℓ^2*(‖v‖*‖v‖))))).mono'
    h.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  by_cases hg : g ∈ tsupport f.val
  · exact le_max_of_le_left (hC g hg)
  have h1 : fderiv ℝ f.val g = 0 := by
    by_contra he
    exact hg (tsupport_fderiv_subset ℝ (subset_closure he))
  have hg0 : coreGrad f g = 0 := by ext j; simp [coreGrad,h1]
  have h2 (j : Fin p) : fderiv ℝ (fun z => coreGrad f z j) g = 0 := by
    by_contra he
    apply hg
    apply tsupport_fderiv_subset ℝ
    apply closure_mono (s:=Function.support (fun z => coreGrad f z j)) _ (tsupport_fderiv_subset ℝ (subset_closure he))
    intro z hz hzz
    apply hz
    simp [coreGrad,hzz]
  have hp : corePenalty f g = 0 := by simp [corePenalty,hg0,h2]
  apply le_max_of_le_right
  rw [Real.norm_of_nonneg (tilt_nonneg A hl t x v i f g)]
  simp only [tiltIntegrand,hg0,mulVec_zero,smul_zero,add_zero,hp]
  apply mul_le_mul (weight_bounds hl _ _).2 _ (mul_nonneg (by positivity) (shareCov_nonneg _ _ _))
    (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold shareCov
  exact (sub_le_self _ (mul_self_nonneg _)).trans
    (((le_abs_self _).trans (meanShift_bound _ _ _)).trans (norm_mul_le _ _))

universe u

def TiltIdentity : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ (A : Matrix (Fin p) (Fin p) ℝ), (∀ j, (A*A.transpose) j j = 1) →
    ∀ {ℓ t : ℝ}, 0 < ℓ → t ∈ Ioo (0:ℝ) (1/2) → ∀ x v i,
    IsGLB (Set.range (tiltCost A ℓ t x v i)) (weightedCurvature ℓ (noise A t) x v i)

theorem H1_of_tilt_identity (h : TiltIdentity) : H1Target.{u} := by
  apply H1_of_variational
  intro p hp A hu ℓ t hl ht x v i
  exact ⟨tilt_integrable A hl t x v i,h hp A hu hl ht x v i⟩

theorem unrestricted_of_tilt_identity (h : TiltIdentity) : UnrestrictedCLT.{u} :=
  unrestricted_of_H1 (H1_of_tilt_identity h)

end SharpV9
