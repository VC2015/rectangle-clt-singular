import SharpV9.QGradient

/-! Only an upper bound on the derivative of the drift field is needed.
It suffices that the local error in the paper is at most half of K. -/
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

open Matrix

def DriftUpper (V : Faces p → Faces p)
    (P K : Faces p → Matrix (Face p) (Face p) ℝ) (δ : ℝ) : Prop :=
  ∀ x y v, ‖y-x‖ ≤ 4*δ → ∃ d, HasDerivAt
    (fun u => ∑ i, V (scoreLine y v u) i * v i) d 0 ∧
      d ≤ 2*quad (P x) v - quad (K x) v/2

theorem line_upper {a L : ℝ} (ha : 0 < a) (F : ℝ → ℝ)
    (hh : ∀ r ∈ Icc 0 a, ∃ d, HasDerivAt F d r ∧ d ≤ L) :
    F a - F 0 ≤ a*L := by
  have hc : ContinuousOn F (Icc 0 a) := by
    intro r hr
    obtain ⟨d,hd,_⟩ := hh r hr
    exact hd.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (Ioo 0 a) := by
    intro r hr
    obtain ⟨d,hd',_⟩ := hh r (Ioo_subset_Icc_self hr)
    exact hd'.differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope F ha hc hd
  obtain ⟨d,hd',hL⟩ := hh r (Ioo_subset_Icc_self hr)
  rw [hd'.deriv,sub_zero] at he
  rw [he,div_le_iff₀ ha,mul_comm] at hL
  exact hL

theorem drift_upper_row (s : FaceSmoother p) {t : ℝ} (hm : t ∈ Icc (0:ℝ) (1/2))
    {V : Faces p → Faces p} {P K : Faces p → Matrix (Face p) (Face p) ℝ}
    (hs : DriftUpper V P K δ) (z : Vector p) (v : ℝ) {u w : Vector p}
    (hu : ‖u‖ ≤ δ) (hw : ‖w‖ ≤ δ) :
    let x := maskInput s t (z+w) v
    let a := thinningScale t
    let q := thinningProbability t
    driftChange q (pullRows s t V) z v u ≤
      (q*a*2)*quad (P x) (signs u) + (-(q*a)/2)*quad (K x) (signs u) := by
  intro x a q
  let F := fun r => ∑ j, V (scoreLine (maskInput s t z v) (signs u) r) j * signs u j
  have ha : 0 < a := by unfold a thinningScale; linarith [hm.1]
  have hq : 0 ≤ q := thinningProbability_nonneg (by linarith [hm.2])
  have hh (r) (hr : r ∈ Icc 0 a) : ∃ d, HasDerivAt F d r ∧
      d ≤ 2*quad (P x) (signs u) - quad (K x) (signs u)/2 := by
    obtain ⟨d,hd,hL⟩ := hs x _ (signs u) (mask_distance s hm z v hu hw hr)
    exact ⟨d,line_at (fun y => ∑ j, V y j * signs u j)
      (maskInput s t z v) (signs u) r hd,hL⟩
  have he : driftChange q (pullRows s t V) z v u = q*(F a - F 0) := by
    simp only [driftChange,rowDelta,zero_mul,zero_add,rowSlope,pullRows,maskInput_add,
      F,a,show scoreLine (maskInput s t z v) (signs u) 0 = maskInput s t z v by simp [scoreLine]]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (line_upper ha F hh) hq).trans (le_of_eq (by ring))

theorem copied_linear (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (P K : Matrix (Face p) (Face p) ℝ) (a b : ℝ)
    (f : Fin n → Vector p → ℝ) (hf : ∀ i, Continuous (f i))
    (he : ∀ i u, ‖u‖ ≤ δ →
      f i u ≤ a * quad P (signs u) + b * quad K (signs u)) :
    (∑ i, ∫ ω, f i (ξ i ω) ∂μ) ≤ a * (factor A*(factor A).transpose * P).trace +
      b * (factor A*(factor A).transpose * K).trace := by
  rw [←common_trace h A hA P,←common_trace h A hA K,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi : Integrable (fun ω => f i (ξ i ω)) μ := by
    obtain ⟨M,hm⟩ := (isCompact_closedBall (0:Vector p) δ).exists_bound_of_continuousOn
      (hf i).continuousOn
    refine (integrable_const M).mono' ((hf i).measurable.comp (h.measurable i)).aestronglyMeasurable ?_
    filter_upwards [h.bounded i] with ω hω
    exact hm _ (by simpa using hω)
  have hP := (quad_integral h P i).1.const_mul a
  have hK := (quad_integral h K i).1.const_mul b
  rw [←integral_const_mul,←integral_const_mul,←integral_add hP hK]
  apply integral_mono_ae hi (hP.add hK)
  filter_upwards [h.bounded i] with ω hω
  exact he i _ hω

end SharpV9
