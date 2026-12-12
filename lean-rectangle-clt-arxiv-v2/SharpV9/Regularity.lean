import SharpV9.FlowActual

/-! The full trace and signed drift remain continuous through time zero.
Compactness is available for each fixed array. We use no uniform lower
bound on a face density as the dimension or offsets vary. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 120000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix Metric

theorem selector_continuous (h : BoundedIndependentHypotheses μ ξ δ)
    {g : ℝ → Vector p → ℝ → ℝ}
    (hg : Continuous (fun r : ℝ × Vector p × ℝ => g r.1 r.2.1 r.2.2)) :
    ContinuousOn (selectorValue μ ξ g) (Icc (0:ℝ) 1) := by
  have hs := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    ((isCompact_closedBall (0:Vector p) (n*δ)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  unfold selectorValue
  apply continuousOn_finset_sum
  intro m _
  have hw : ContinuousOn (fun t => Kane.maskWeight (thinningProbability t) m) (Icc (0:ℝ) 1) :=
    fun t ht => (hasDerivAt_maskWeight_thinning m ht.1).continuousAt.continuousWithinAt
  apply hw.mul
  unfold maskMean
  apply continuousOn_of_dominated (bound:=fun _ => M)
  · exact fun t _ => (mask_measurable h.measurable m hg t).aestronglyMeasurable
  · intro t ht
    filter_upwards [mask_ae h m] with q hq
    exact hm (t,maskObservationSum ξ m q.1,q.2) ⟨ht,hq⟩
  · exact integrable_const M
  · filter_upwards with q
    have hc : Continuous (fun t : ℝ => (t,maskObservationSum ξ m q.1,q.2)) :=
      continuous_id.prodMk continuous_const
    exact (hg.comp hc).continuousOn

theorem maskJoint (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {K : ℝ → Faces p → Matrix (Face p) (Face p) ℝ}
    (hc : ∀ i j, Continuous (fun r : ℝ × Faces p => K r.1 r.2 i j)) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskCost s A (K r.1) r.1 r.2.1 r.2.2) := by
  simp only [maskCost, Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  have hg := compose_time (f:=fun t x => K t x j i) (hc j i) (maskInput_continuous s)
  exact continuous_const.mul hg

theorem regError_continuous (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    ContinuousOn (regError μ ξ s A hb ht hd) (Icc (0:ℝ) 1) := by
  let F (t) := maskCost s A (fullAt s A hb ht hd t) t
  have hf : Continuous (fun r : ℝ × Vector p × ℝ => F r.1 r.2.1 r.2.2) := by
    apply maskJoint s A (K:=fullAt s A hb ht hd)
    intro i j
    exact compose_time (f:=fun u y => fullMatrix s.bandwidth (noise A u) y i j)
      (full_continuous A s.bandwidth_pos i j) (joint_solution A s.bandwidth_pos hb ht hd)
  have he : regError μ ξ s A hb ht hd = (fun t =>
      selectorValue μ ξ F t - selectorValue μ ξ (maskEnergy s A hb ht hd) t) := by
    unfold regError selectorValue maskMean F
    rfl
  rw [he]
  exact (selector_continuous h (g:=F) hf).sub
    (selector_continuous h (g:=maskEnergy s A hb ht hd) (maskEnergy_continuous s A hb ht hd))

theorem drift_continuous (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    ContinuousOn (fun t => meanDrift μ ξ s t (driftField s A hb ht hd t)) (Icc (0:ℝ) 1) := by
  let F (t) (z : Vector p) (v : ℝ) := rowSlope (pullRows s t (driftField s A hb ht hd t)) z v z
  have hc : Continuous (fun r : ℝ × Vector p × ℝ =>
      pullRows s r.1 (driftField s A hb ht hd r.1) r.2.1 r.2.2) :=
    compose_time (f:=fun u => totalGradient s.bandwidth (noise A u))
      (totalGradient_continuous A s.bandwidth_pos) (mask_solution_continuous s A hb ht hd)
  have hv : Continuous (fun r : ℝ × Vector p × ℝ => signs r.2.1) :=
    signs_continuous.comp (continuous_fst.comp continuous_snd)
  have hf : Continuous (fun r : ℝ × Vector p × ℝ => F r.1 r.2.1 r.2.2) := by
    apply continuous_finset_sum
    intro j _
    have h1 := (continuous_apply j).comp hc
    have h2 := (continuous_apply j).comp hv
    exact h1.mul h2
  have ha : Continuous thinningScale := continuous_const.add continuous_id
  have he : (fun t => meanDrift μ ξ s t (driftField s A hb ht hd t)) =
      fun t => thinningScale t * selectorValue μ ξ F t := by
    unfold meanDrift selectorValue maskMean driftMean F
    rfl
  rw [he]
  exact ha.continuousOn.mul (selector_continuous h (g:=F) hf)

theorem residual_continuous (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    ContinuousOn (residual μ ξ s A hb ht hd) (Icc (0:ℝ) 1) :=
  (continuousOn_const.mul (regError_continuous h s A hb ht hd)).add
    (continuousOn_const.mul (drift_continuous h s A hb ht hd).abs)

end SharpV9
