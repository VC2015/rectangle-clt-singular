import SharpV9.Continuity

/-! Differentiating a fixed mask. The integrands only have to be
continuously bounded on a compact set of times, sums and shifts. -/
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

open Filter Topology Metric

def maskMean (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (mask : Kane.Cube n) (g : ℝ → Vector p → ℝ → ℝ) (t : ℝ) :=
  ∫ q, g t (maskObservationSum ξ mask q.1) q.2 ∂μ.prod unitShift

omit [IsProbabilityMeasure μ] in
theorem mask_ae (h : BoundedIndependentHypotheses μ ξ δ) (mask : Kane.Cube n) :
    ∀ᵐ q ∂μ.prod unitShift, maskObservationSum ξ mask q.1 ∈ closedBall (0:Vector p) (n*δ) ∧
      q.2 ∈ Icc (0:ℝ) 1 := by
  have h0 : ∀ᵐ v ∂unitShift, v ∈ Icc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=unitShift)).ae
    (maskObservationSum_bounded μ ξ h.delta_nonneg h.bounded mask),
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=unitShift)).ae h0] with q hq hv
  exact ⟨by simpa [Metric.mem_closedBall] using hq,hv⟩

theorem mask_measurable (hξ : ∀ i, Measurable (ξ i)) (mask : Kane.Cube n)
    {g : ℝ → Vector p → ℝ → ℝ}
    (hg : Continuous (fun r : ℝ × Vector p × ℝ => g r.1 r.2.1 r.2.2)) (t : ℝ) :
    Measurable (fun q : Ω × ℝ => g t (maskObservationSum ξ mask q.1) q.2) :=
  hg.measurable.comp (measurable_const.prodMk
    (((measurable_maskObservationSum ξ hξ mask).comp measurable_fst).prodMk measurable_snd))

theorem mask_integrable (h : BoundedIndependentHypotheses μ ξ δ) (mask : Kane.Cube n)
    {g : ℝ → Vector p → ℝ → ℝ}
    (hg : Continuous (fun r : ℝ × Vector p × ℝ => g r.1 r.2.1 r.2.2)) (t : ℝ) :
    Integrable (fun q => g t (maskObservationSum ξ mask q.1) q.2) (μ.prod unitShift) := by
  have hs := (isCompact_singleton (x:=t)).prod
    ((isCompact_closedBall (0:Vector p) (n*δ)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine (integrable_const M).mono' (mask_measurable h.measurable mask hg t).aestronglyMeasurable ?_
  filter_upwards [mask_ae h mask] with q hq
  exact hm (t,maskObservationSum ξ mask q.1,q.2) ⟨rfl,hq⟩

theorem maskMean_deriv (h : BoundedIndependentHypotheses μ ξ δ) (mask : Kane.Cube n)
    {g d : ℝ → Vector p → ℝ → ℝ}
    (hg : Continuous (fun r : ℝ × Vector p × ℝ => g r.1 r.2.1 r.2.2))
    (hd : Continuous (fun r : ℝ × Vector p × ℝ => d r.1 r.2.1 r.2.2))
    (hgd : ∀ r, 0 < r → ∀ z v, HasDerivAt (fun u => g u z v) (d r z v) r)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (maskMean μ ξ mask g) (maskMean μ ξ mask d t) t := by
  have hs := (isCompact_closedBall t (t/2)).prod
    ((isCompact_closedBall (0:Vector p) (n*δ)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  have hB : ∀ᵐ q ∂μ.prod unitShift, ∀ r ∈ ball t (t/2),
      ‖d r (maskObservationSum ξ mask q.1) q.2‖ ≤ M := by
    filter_upwards [mask_ae h mask] with q hq
    exact fun r hr => hm (r,maskObservationSum ξ mask q.1,q.2) ⟨ball_subset_closedBall hr,hq⟩
  have hp (r) (hr : r ∈ ball t (t/2)) : 0 < r := by
    rw [mem_ball,Real.dist_eq] at hr
    linarith [(abs_lt.mp hr).1]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u q => g u (maskObservationSum ξ mask q.1) q.2)
    (F':=fun u q => d u (maskObservationSum ξ mask q.1) q.2)
    (μ:=μ.prod unitShift) (x₀:=t) (bound:=fun _ => M) (ε:=t/2) (by positivity)
    (Eventually.of_forall fun r => (mask_measurable h.measurable mask hg r).aestronglyMeasurable)
    (mask_integrable h mask hg t) (mask_measurable h.measurable mask hd t).aestronglyMeasurable
    hB (integrable_const M) (ae_of_all _ fun _ r hr => hgd r (hp r hr) _ _)).2

end SharpV9
