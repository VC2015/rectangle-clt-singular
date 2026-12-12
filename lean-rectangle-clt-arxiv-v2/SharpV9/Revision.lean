import SharpV9.UnifiedIntegral
import SharpV9.AbsoluteTime
import SharpV9.MollifiedLimits

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

/-- The actual masked sum has an integrable norm under its pushed-forward law. -/
theorem raw_first_moment (h : BoundedIndependentHypotheses μ ξ δ)
    {t : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2)) :
    Integrable (fun x => ‖x‖) (rawLaw μ ξ t) := by
  let g := fun _ : Fin n => true
  letI := group_probability h g true hm
  letI := group_probability h g false hm
  rw [raw_split h g hm]
  apply (integrable_map_measure measurable_norm.aestronglyMeasurable
    (measurable_fst.add measurable_snd).aemeasurable).mpr
  have hx := (group_norm_integrable h g true hm).mul_prod
    (integrable_const (μ:=groupLaw μ ξ t g false) (1:ℝ))
  have hy := (integrable_const (μ:=groupLaw μ ξ t g true) (1:ℝ)).mul_prod
    (group_norm_integrable h g false hm)
  apply (hx.add hy).mono' (measurable_fst.add measurable_snd).norm.aestronglyMeasurable
  filter_upwards with z
  simpa only [Function.comp_apply,Pi.add_apply,norm_norm,mul_one,one_mul] using norm_add_le z.1 z.2

theorem mean_le_absolute (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) (1/2)) :
    |meanDrift μ ξ s t (driftField s A hb ht hd t)| ≤ absoluteDrift μ ξ s A hb ht hd t := by
  rw [raw_drift h s A hb ht hd ⟨hm.1,by linarith [hm.2]⟩,absoluteDrift]
  have hD := diagonal_measurable (D:=absShift s A hb ht hd t) (absShift_measurable s A hb ht hd t)
  have hi := ((raw_first_moment h hm).const_mul (3/s.bandwidth^2)).mono'
    hD.aestronglyMeasurable (ae_of_all _ fun x => absShift_bound s A hb ht hd t x x)
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi
    (ae_of_all _ fun x => abs_integral_le_integral_abs)

/-- Feed both V10 bounds into the original signed heat calculation. -/
theorem revision_estimates (hs : SpatialTarget) : EstimatesTarget.{u} := by
  obtain ⟨B,d,hB,hd,h9,hh⟩ := hs
  let D := driftConstant ridgeConstant
  have hD : 0 < D := by
    have h1 := intrinsicBoundaryConstant_pos
    have h2 := ridgeConstant_pos
    unfold D driftConstant
    positivity
  have h0 := unifiedConstant_pos
  refine ⟨B,1,d,4*unifiedConstant+4*D,hB,zero_lt_one,le_rfl,hd,h9,by positivity,?_⟩
  intro Ω _ p n μ _ ξ δ h hp hu A hA s _ he hw g hg b c hb hbc hc β τ hβ hτ hr ha l hl hld
  have hδ : δ ≤ s.bandwidth :=
    (le_mul_of_one_le_left h.delta_nonneg (by linarith : 1 ≤ B)).trans he
  have hdiag (j) : (A*A.transpose) j j = 1 := by rw [hA,hu]
  constructor
  · intro t ht
    exact hh hp s A hdiag hβ hτ hl (h.delta_pos hp hu) he hld ⟨hb.trans_lt ht.1,ht.2.trans_le hc⟩
  have hinter := Icc_subset_Icc hb (show c ≤ 1 by linarith)
  have hi := ((regError_continuous h s A hβ hτ hl).mono hinter).intervalIntegrable_of_Icc (μ:=volume) hbc
  have hj := ((drift_continuous h s A hβ hτ hl).abs.mono hinter).intervalIntegrable_of_Icc (μ:=volume) hbc
  have hk := ((absolute_continuous h s A hβ hτ hl).mono hinter).intervalIntegrable_of_Icc (μ:=volume) hbc
  have hDrift := (intervalIntegral.integral_mono_on hbc hj hk
    (fun t ht => mean_le_absolute h s A hβ hτ hl ⟨hb.trans ht.1,ht.2.trans hc⟩)).trans
    (integrated_absolute_drift h hp hu hg s hδ hw A hA hβ hτ hl hb hbc hc ha)
  have hReg := unified_regularization h hp hg s hδ A hdiag hb hbc hc hβ hτ hl hr ha
  unfold residual
  rw [intervalIntegral.integral_add (hi.const_mul 4) (hj.const_mul 4),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hκ := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  unfold D
  have hL : 1 ≤ dimensionLog p := log_exp_mul_nat_ge_one hp
  linarith only [hReg,hDrift,mul_le_mul_of_nonneg_right hL
    (mul_nonneg h0.le hκ)]

theorem revision_H1 (h : TiltIdentity) : H1Target.{u} := by
  apply estimates_to_H1
  apply revision_estimates
  apply spatial_of_curvature
  apply curvature_of_variational
  intro p hp A hu ℓ t hl ht x v i
  exact ⟨tilt_integrable A hl t x v i,h hp A hu hl ht x v i⟩

end SharpV9
