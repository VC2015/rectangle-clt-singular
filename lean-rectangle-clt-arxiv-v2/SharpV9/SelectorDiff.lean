import SharpV9.Motion
import SharpV9.MaskIntegral

/-! Differentiate the genuine finite expansion. The first term comes
from changing each mask probability. The second takes account of both
the deterministic amplitude and the heat equation. -/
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

open Filter Topology

def selectorValue (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (g : ℝ → Vector p → ℝ → ℝ) (t : ℝ) :=
  ∑ m, Kane.maskWeight (thinningProbability t) m * maskMean μ ξ m g t

def selectorRate (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (g d : ℝ → Vector p → ℝ → ℝ) (t : ℝ) :=
  ∑ m, (selectorWeightDerivative (thinningProbability t) ((t-3)/(1+t)^3) m *
      maskMean μ ξ m g t + Kane.maskWeight (thinningProbability t) m * maskMean μ ξ m d t)

theorem selector_deriv (h : BoundedIndependentHypotheses μ ξ δ)
    {g d : ℝ → Vector p → ℝ → ℝ}
    (hg : Continuous (fun r : ℝ × Vector p × ℝ => g r.1 r.2.1 r.2.2))
    (hd : Continuous (fun r : ℝ × Vector p × ℝ => d r.1 r.2.1 r.2.2))
    (hgd : ∀ r, 0 < r → ∀ z v, HasDerivAt (fun u => g u z v) (d r z v) r)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (selectorValue μ ξ g) (selectorRate μ ξ g d t) t := by
  unfold selectorValue selectorRate
  apply HasDerivAt.sum
  intro m _
  exact (hasDerivAt_maskWeight_thinning m ht.le).mul (maskMean_deriv h m hg hd hgd ht)

theorem expected_as_sum (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Icc (0:ℝ) 1) :
    valuePath s μ ξ A hb ht hd t = selectorValue μ ξ (onMask s A hb ht hd) t := by
  rw [valuePath_selector μ h.measurable s A hb ht hd htm]
  apply Finset.sum_congr rfl
  intro m _
  have hi := mask_integrable h m (g:=onMask s A hb ht hd) (onMask_continuous s A hb ht hd) t
  rw [maskMean, integral_prod _ hi]
  rfl

theorem valuePath_deriv (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (valuePath s μ ξ A hb ht hd)
      (selectorRate μ ξ (onMask s A hb ht hd) (maskVelocity s A hb ht hd) t) t := by
  have h0 := selector_deriv h (g:=onMask s A hb ht hd) (d:=maskVelocity s A hb ht hd)
    (onMask_continuous s A hb ht hd) (maskVelocity_continuous s A hb ht hd)
    (fun _ hr => onMask_deriv s A hb ht hd hr) htm.1
  apply h0.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds htm.1 htm.2] with r hr
  exact expected_as_sum h s A hb ht hd hr

end SharpV9
