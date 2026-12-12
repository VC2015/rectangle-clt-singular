import SharpV9.Copy

/-! The copy covariance and signed heat term cancel at each realized score.
The remaining deterministic input is the local variation of the Hessian. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 300000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix FaceSmoother

theorem heat_combine {σ d t e a b : ℝ}
    (h : σ * (d-t/2) ≤ a) (g : σ * (e+t/2) ≤ b) : σ * (d+e) ≤ a+b := by
  linarith only [h,g]

theorem row_section {F : Vector p → ℝ → Vector p → ℝ}
    (hc : Continuous (fun r : Vector p × ℝ × Vector p => F r.1 r.2.1 r.2.2))
    (z : Vector p) (v : ℝ) : Continuous (F z v) := by
  have h : Continuous (fun u : Vector p => (z,v,u)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact hc.comp h

theorem pointwise_first (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l t σ B : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Ioc (0:ℝ) (1/2)) (hσ : |σ| ≤ 1) (hsg : σ*l = |l|)
    (K : Faces p → Matrix (Face p) (Face p) ℝ)
    (hs : RowStable (pathHessian A s.bandwidth_pos hb ht hd t) K δ B)
    (m : Kane.Cube n) (ω : Ω) (hw : ∀ i, ‖ξ i ω‖ ≤ δ) (v : ℝ) :
    let z := maskObservationSum ξ m ω
    let x := maskInput s t z v
    let y := solvedAt A s.bandwidth_pos hb ht hd t x
    σ*(maskTrace s A hb ht hd t z v + ∑ i, ∫ ω', rowChange s A hb ht hd t
        (maskObservationSum ξ (Function.update m i false) ω) v (ξ i ω') ∂μ) ≤
      -|l|/4 * traceEnergy A s.bandwidth τ t y +
        (4*B)*(factor A*(factor A).transpose * K x).trace := by
  intro z x y
  let H := pathHessian A s.bandwidth_pos hb ht hd t
  let f (i : Fin n) := rowChange s A hb ht hd t
    (maskObservationSum ξ (Function.update m i false) ω) v
  have hc (i) : Continuous (f i) :=
    row_section (F:=rowChange s A hb ht hd t) (change_continuous s A hb ht hd t)
      (maskObservationSum ξ (Function.update m i false) ω) v
  have hm : t ∈ Icc (0:ℝ) (1/2) := ⟨htm.1.le,htm.2⟩
  have he (i : Fin n) (u : Vector p) (hu : ‖u‖ ≤ δ) :
      |f i u + quad (H x) (signs u)/2| ≤ 4*B * quad (K x) (signs u) := by
    rw [mul_assoc 4 B]
    refine row_error s A hb ht hd hm (maskObservationSum ξ (Function.update m i false) ω)
      v u (L:=quad (H x) (signs u)) (b:=B * quad (K x) (signs u)) ?_
    intro r hr
    refine hs x (scoreLine (maskInput s t (maskObservationSum ξ (Function.update m i false) ω) v)
      (signs u) r) (signs u) ?_
    have h0 : ‖if m i then ξ i ω else 0‖ ≤ δ := by
      split
      · exact hw i
      · simpa using h.delta_nonneg
    unfold x z
    rw [maskObservationSum_eq_leaveOne_add ξ m i ω]
    exact mask_distance s hm _ v hu h0 hr
  have ha := path_damping A s.bandwidth_pos hb ht hd htm.1 hsg x
  rw [(path_time A s.bandwidth_pos hb ht hd htm.1 x).deriv] at ha
  exact heat_combine ha (copy_trace_bound h A hA (H x) (K x) (4*B) σ hσ f hc he)

end SharpV9
