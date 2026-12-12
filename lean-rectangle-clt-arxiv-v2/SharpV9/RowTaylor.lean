import SharpV9.Taylor

/-! A deterministic comparison for the exact one-observation error
in the derivative. The comparison value may depend on a common base
point and an independent copy of the observation. -/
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

open Matrix FaceSmoother

theorem line_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Faces p → E) (x v : Faces p) {d : E} (r : ℝ)
    (h : HasDerivAt (fun u => f (scoreLine (scoreLine x v r) v u)) d 0) :
    HasDerivAt (fun u => f (scoreLine x v u)) d r := by
  have he (u) : scoreLine x v (r+u) = scoreLine (scoreLine x v r) v u := by
    simp only [scoreLine,add_smul,add_assoc]
  have h0 (y : Faces p) : scoreLine y v 0 = y := by simp [scoreLine]
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  simp only [zero_add,h0] at h
  simp only [he]
  exact h

def quad (H : Matrix (Face p) (Face p) ℝ) (v : Faces p) :=
  ∑ i, (H *ᵥ v) i * v i

theorem path_line_deriv (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x v : Faces p) (r : ℝ) :
    HasDerivAt (fun u => ∑ i, pathGradient A hl hb ht hd t (scoreLine x v u) i * v i)
      (quad (pathHessian A hl hb ht hd t (scoreLine x v r)) v) r := by
  have h := line_at (pathGradient A hl hb ht hd t) x v r
    (path_second A hl hb ht hd t (scoreLine x v r) v)
  apply HasDerivAt.sum
  intro i _
  exact (hasDerivAt_pi.mp h i).mul_const (v i)

theorem maskInput_add (s : FaceSmoother p) (t : ℝ) (v : ℝ) (z u : Vector p) :
    maskInput s t (z+u) v = scoreLine (maskInput s t z v) (signs u) (thinningScale t) := by
  funext i
  cases hi : i.2 <;>
    simp [maskInput,faceInput,faceScore,scoreLine,signs,normalDot,hi] <;> ring

theorem row_error (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t b L : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Icc (0:ℝ) (1/2)) (z : Vector p) (v : ℝ) (u : Vector p)
    (hh : ∀ r ∈ Icc 0 (thinningScale t),
      |quad (pathHessian A s.bandwidth_pos hb ht hd t
        (scoreLine (maskInput s t z v) (signs u) r)) (signs u) - L| ≤ b) :
    |rowDelta (thinningProbability t) ((t-3)/(1+t)^3) (thinningScale t)
      (onMask s A hb ht hd t) (maskRows s A hb ht hd t) z v u + L/2| ≤ 4*b := by
  let x := maskInput s t z v
  let d := signs u
  let F := fun r => pathKernel A s.bandwidth_pos hb ht hd t (scoreLine x d r)
  let G := fun r => ∑ i, pathGradient A s.bandwidth_pos hb ht hd t (scoreLine x d r) i * d i
  have hF (r) : HasDerivAt F (G r) r :=
    line_at (pathKernel A s.bandwidth_pos hb ht hd t) x d r
      (path_first A s.bandwidth_pos hb ht hd t (scoreLine x d r) d)
  have h := calibrated_error htm hF (path_line_deriv A s.bandwidth_pos hb ht hd t x d) hh
  have he : scoreLine x d 0 = x := by simp [scoreLine]
  simp only [F,G,he] at h
  unfold rowDelta onMask rowSlope maskRows
  rw [maskInput_add]
  exact h

theorem remainder_copy (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (i : Fin n) (m : Kane.Cube n) :
    maskRemainder μ ξ s A hb ht hd t i m =
      ∫ v, ∫ ω, ∫ ω', rowDelta (thinningProbability t) ((t-3)/(1+t)^3) (thinningScale t)
        (onMask s A hb ht hd t) (maskRows s A hb ht hd t)
        (maskObservationSum ξ (Function.update m i false) ω) v (ξ i ω') ∂μ ∂μ ∂unitShift :=
  rowDelta_copy h (U:=onMask s A hb ht hd) (onMask_continuous s A hb ht hd)
    (maskRows_good s A hb ht hd t) t _ _ _ i m
    (M:=1+|l| * (1/s.bandwidth)) (fun z v => pathKernel_norm A s.bandwidth_pos hb ht hd t
      (maskInput s t z v))

end SharpV9
