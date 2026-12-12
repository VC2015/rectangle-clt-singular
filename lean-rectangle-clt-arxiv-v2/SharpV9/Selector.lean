import SharpV9.Continuous
import RectangleCLT.GaussianFourthSelectorBounds

/-! A finite mask expansion transfers continuity of a bounded kernel
to the law of the time-dependent masked sum. This includes time zero. -/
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

theorem raw_selector (hξ : ∀ i, Measurable (ξ i)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {G : Vector p → ℝ} (hm : Measurable G) {M : ℝ} (hb : ∀ x, ‖G x‖ ≤ M) :
    (∫ x, G x ∂rawLaw μ ξ t) = ∑ mask, Kane.maskWeight (thinningProbability t) mask *
        ∫ ω, G (thinningScale t • maskObservationSum ξ mask ω) ∂μ := by
  rw [rawLaw,integral_map (measurable_arraySum p n).aemeasurable hm.aestronglyMeasurable]
  apply integral_bernoulliArrayLaw_comp_arraySum_eq_sum μ ξ hξ ht.1 ht.2 G hm
  intro mask
  letI : IsProbabilityMeasure (μ.map (retainedArray ξ t mask)) :=
    isProbabilityMeasure_map (measurable_retainedArray ξ hξ t mask).aemeasurable
  exact (integrable_const M).mono' (hm.comp (measurable_arraySum p n)).aestronglyMeasurable
    (ae_of_all _ fun _ => hb _)

theorem raw_continuous (μ : Measure Ω) [IsProbabilityMeasure μ] (hξ : ∀ i, Measurable (ξ i))
    {G : ℝ → Vector p → ℝ} (hc : Continuous (fun r : ℝ × Vector p => G r.1 r.2))
    {M : ℝ} (hb : ∀ t x, ‖G t x‖ ≤ M) :
    ContinuousOn (fun t => ∫ x, G t x ∂rawLaw μ ξ t) (Icc (0:ℝ) 1) := by
  have hi (mask : Kane.Cube n) :
      Continuous (fun t => ∫ ω, G t (thinningScale t • maskObservationSum ξ mask ω) ∂μ) := by
    apply continuous_of_dominated (bound:=fun _ => M)
    · intro t
      exact (hc.measurable.comp (measurable_const.prodMk
        (measurable_const.smul (measurable_maskObservationSum ξ hξ mask)))).aestronglyMeasurable
    · exact fun _ => ae_of_all _ fun _ => hb _ _
    · exact integrable_const _
    · apply ae_of_all
      intro ω
      have hγ : Continuous thinningScale := continuous_const.add continuous_id
      exact hc.comp (continuous_id.prodMk (hγ.smul continuous_const))
  let f (mask : Kane.Cube n) (t : ℝ) := Kane.maskWeight (thinningProbability t) mask *
    ∫ ω, G t (thinningScale t • maskObservationSum ξ mask ω) ∂μ
  have hf (mask : Kane.Cube n) : ContinuousOn (f mask) (Icc 0 1) := by
    intro t ht
    exact ((hasDerivAt_maskWeight_thinning mask ht.1).continuousAt.mul
      (hi mask).continuousAt).continuousWithinAt
  have hsum : ContinuousOn (fun t => ∑ mask, f mask t) (Icc 0 1) :=
    continuousOn_finset_sum _ (fun mask _ => hf mask)
  apply hsum.congr
  intro t ht
  exact raw_selector hξ ht (G:=G t) (hc.measurable.comp
    (measurable_const.prodMk measurable_id)) (hb t)

def shiftAverage (s : FaceSmoother p) (G : ℝ → Faces p → ℝ) (t : ℝ) (x : Vector p) :=
  ∫ v, G t (faceInput s x (shiftWidth s) v) ∂unitShift

theorem shiftAverage_continuous (s : FaceSmoother p) {G : ℝ → Faces p → ℝ}
    (hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2)) {M : ℝ} (hb : ∀ t y, ‖G t y‖ ≤ M) :
    Continuous (fun r : ℝ × Vector p => shiftAverage s G r.1 r.2) := by
  unfold shiftAverage
  apply continuous_of_dominated (bound:=fun _ => M)
  · intro r
    exact (hc.comp (continuous_const.prodMk
      ((input_continuous s).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hb _ _
  · exact integrable_const _
  · apply ae_of_all
    intro v
    exact hc.comp (continuous_fst.prodMk
      ((input_continuous s).comp (continuous_snd.prodMk continuous_const)))

theorem input_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p)
    {G : ℝ → Faces p → ℝ} (hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2))
    {M : ℝ} (hb : ∀ t y, ‖G t y‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ y, G t y ∂inputLaw s μ ξ t) = ∫ x, shiftAverage s G t x ∂rawLaw μ ξ t := by
  letI := bernoulliArrayLaw_isProbability μ ξ hξ t ht.1 ht.2
  letI : IsProbabilityMeasure (rawLaw μ ξ t) :=
    isProbabilityMeasure_map (measurable_arraySum p n).aemeasurable
  have hm : Measurable (G t) := hc.measurable.comp (measurable_const.prodMk measurable_id)
  rw [inputLaw,integral_map (input_continuous s).measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_prod _ ((integrable_const M).mono'
    (hm.comp (input_continuous s).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => hb _ _))

theorem input_integral_continuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p)
    {G : ℝ → Faces p → ℝ} (hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2))
    {M : ℝ} (hb : ∀ t y, ‖G t y‖ ≤ M) :
    ContinuousOn (fun t => ∫ y, G t y ∂inputLaw s μ ξ t) (Icc (0:ℝ) 1) := by
  have hbd (t x) : ‖shiftAverage s G t x‖ ≤ M := by
    apply (norm_integral_le_integral_norm _).trans
    have hi := (integrable_const (μ:=unitShift) M).mono'
      ((hc.comp (continuous_const.prodMk
        ((input_continuous s).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
      (ae_of_all _ fun v => hb t (faceInput s x (shiftWidth s) v))
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono hi.norm (integrable_const M) (fun v => hb t (faceInput s x (shiftWidth s) v))
  apply (raw_continuous μ hξ (G:=shiftAverage s G) (shiftAverage_continuous s hc hb) hbd).congr
  exact fun _ ht => input_integral μ hξ s hc hb ht

end SharpV9
