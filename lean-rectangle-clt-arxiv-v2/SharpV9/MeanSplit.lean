import SharpV9.DriftLaw

/-! The mean drift is the sum of two ordinary iterated integrals.
The shift and the complementary group are averaged in the inner integral. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 210000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}


theorem linear_section {F : Vector p → Vector p → ℝ → ℝ}
    (hF : Continuous (fun q : Vector p × Vector p × ℝ => F q.1 q.2.1 q.2.2))
    (v z : Vector p) : Continuous (F v z) := by
  have hh : Continuous (fun a : ℝ => (v,z,a)) := by fun_prop
  exact hF.comp hh

theorem drift_row_scale (h : BoundedIndependentHypotheses μ ξ δ)
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C)
    (D : Vector p → ℝ → ℝ) (d : ℝ)
    (he : ∀ z a, d * rowSlope W z a z = D z a) (m : Kane.Cube n) :
    d*driftMean μ ξ W m = ∫ ω, ∫ a, D (maskObservationSum ξ m ω) a ∂unitShift ∂μ := by
  let F := fun (_ : ℝ) z a => rowSlope W z a z
  have hf : Continuous (fun q : ℝ × Vector p × ℝ => F q.1 q.2.1 q.2.2) := by
    have hc : Continuous (fun q : ℝ × Vector p × ℝ => (q.2.1,q.2.2,q.2.1)) := by fun_prop
    exact (slope_continuous hw).comp hc
  have hi : Integrable (fun q => rowSlope W (maskObservationSum ξ m q.1) q.2
      (maskObservationSum ξ m q.1)) (μ.prod unitShift) := mask_integrable h m (g:=F) hf 0
  rw [driftMean,integral_prod _ hi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (he _))

theorem diagonal_measurable {D : Vector p → Vector p → ℝ}
    (hD : Measurable (fun q : Vector p × Vector p => D q.1 q.2)) :
    Measurable (fun x => D x x) := hD.comp (measurable_id.prodMk measurable_id)

theorem raw_drift (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) 1) :
    meanDrift μ ξ s t (driftField s A hb ht hd t) =
      ∫ x, driftShift s A hb ht hd t x x ∂rawLaw μ ξ t := by
  have hl := s.bandwidth_pos
  have hD := diagonal_measurable (D:=driftShift s A hb ht hd t) (driftShift_measurable s A hb ht hd t)
  rw [raw_linear h hm hD (C:=3/s.bandwidth^2) (by positivity)
    (fun x => driftShift_bound s A hb ht hd t x x),meanDrift,Finset.mul_sum]
  let V := driftField s A hb ht hd t
  let W := pullRows s t V
  have hw : GoodRows W (3/s.bandwidth^2) := drift_good s A hb ht hd t
  have he (z : Vector p) (a : ℝ) :
      thinningScale t * rowSlope W z a z =
        driftScalar s A hb ht hd t (thinningScale t • z) (thinningScale t • z) a := by
    unfold driftScalar driftDot rowSlope W V pullRows maskInput
    rw [signs_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_left_comm]
  have hh := drift_row_scale h hw
    (fun z => driftScalar s A hb ht hd t (thinningScale t • z) (thinningScale t • z))
    (thinningScale t) he m
  exact congrArg (fun r => Kane.maskWeight (thinningProbability t) m * r) hh

theorem group_norm_integrable (h : BoundedIndependentHypotheses μ ξ δ)
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2)) :
    Integrable (fun x => ‖x‖) (groupLaw μ ξ t g b) := by
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t hm.1 (by linarith [hm.2])
  have hh := group_hyp h g b hm
  have hi : Integrable (groupTotal p g b) (bernoulliArrayLaw μ ξ t) :=
    integrable_finset_sum Finset.univ (fun i _ => (integrable_const (2*δ)).mono'
      (hh.measurable i).aestronglyMeasurable (hh.bounded i))
  exact (integrable_map_measure measurable_norm.aestronglyMeasurable
    (group_total_measurable g b).aemeasurable).mpr hi.norm

theorem driftShift_add (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (x y z : Vector p) :
    driftShift s A hb ht hd t (x+y) z =
      driftShift s A hb ht hd t x z + driftShift s A hb ht hd t y z := by
  have hc (v : Vector p) := linear_section (F:=driftScalar s A hb ht hd t)
    (driftScalar_continuous s A hb ht hd t) v z
  have hi (v) : Integrable (driftScalar s A hb ht hd t v z) unitShift :=
    (integrable_const _).mono' (hc v).aestronglyMeasurable
      (ae_of_all _ (driftScalar_bound s A hb ht hd t v z))
  unfold driftShift
  rw [←integral_add (hi x) (hi y)]
  apply integral_congr_ae
  filter_upwards with a
  simp only [driftScalar,driftDot,signs,FaceSmoother.normalDot_add,mul_add,Finset.sum_add_distrib]

end SharpV9
