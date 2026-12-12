import SharpV9.Copy

/-! Every copied observation and masked sum lies in a fixed compact ball
almost surely. This justifies averaging over a copy before the other laws. -/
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

open Metric

def copied (μ : Measure Ω) (ξ : Fin n → Ω → Vector p) (m : Kane.Cube n) (i : Fin n)
    (F : Vector p → ℝ → Vector p → ℝ) (q : Ω × ℝ) :=
  ∫ u, F (maskObservationSum ξ (Function.update m i false) q.1) q.2 (ξ i u) ∂μ

theorem copied_integrable (h : BoundedIndependentHypotheses μ ξ δ)
    (m : Kane.Cube n) (i : Fin n) {F : Vector p → ℝ → Vector p → ℝ}
    (hc : Continuous (fun r : Vector p × ℝ × Vector p => F r.1 r.2.1 r.2.2)) :
    Integrable (copied μ ξ m i F) (μ.prod unitShift) := by
  let Z := maskObservationSum ξ (Function.update m i false)
  let w := fun r : (Ω × ℝ) × Ω => (Z r.1.1,r.1.2,ξ i r.2)
  have hz := measurable_maskObservationSum ξ h.measurable (Function.update m i false)
  have hw : Measurable w := ((hz.comp measurable_fst).comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk ((h.measurable i).comp measurable_snd))
  have hs := (isCompact_closedBall (0:Vector p) (n*δ)).prod
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_closedBall (0:Vector p) δ))
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun r : (Ω × ℝ) × Ω => F (Z r.1.1) r.1.2 (ξ i r.2))
      ((μ.prod unitShift).prod μ) := by
    refine (integrable_const M).mono' (hc.measurable.comp hw).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ.prod unitShift) (ν:=μ)).ae
      (mask_ae h (Function.update m i false)),
      (Measure.quasiMeasurePreserving_snd (μ:=μ.prod unitShift) (ν:=μ)).ae (h.bounded i)]
      with r hr hu
    exact hm (w r) ⟨hr.1,hr.2,by simpa [w,mem_closedBall] using hu⟩
  exact hi.integral_prod_left

theorem remainder_integral (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (i : Fin n) (m : Kane.Cube n) :
    maskRemainder μ ξ s A hb ht hd t i m =
      ∫ q, copied μ ξ m i (rowChange s A hb ht hd t) q ∂μ.prod unitShift := by
  rw [integral_prod_symm _ (copied_integrable h m i
    (F:=rowChange s A hb ht hd t) (change_continuous s A hb ht hd t))]
  exact remainder_copy h s A hb ht hd t i m

end SharpV9
