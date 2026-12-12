import SharpV9.Slope

/-! Both fluctuations can be expressed using the same omitted row.
Subtract the derivative at the omitted sum before applying Taylor's
formula. Its integral is zero by independence and centering. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 360000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}


def centeredRow (q c a : ℝ) (V : Kane.Cube n → ℝ)
    (G : Fin n → Kane.Cube n → ℝ) (i : Fin n) (m : Kane.Cube n) :=
  let on := Function.update m i true
  let off := Function.update m i false
  c*(V on - V off - a*G i off) + q*(G i on - G i off)

theorem regroup (q c a : ℝ) (V S : Kane.Cube n → ℝ) (G : Fin n → Kane.Cube n → ℝ)
    (hc : ∀ i m, G i (Function.update m i false) = 0) :
    (∑ m, (selectorWeightDerivative q c m * V m +
      Kane.maskWeight q m * (S m + ∑ i, if m i then G i m else 0))) =
      (∑ m, Kane.maskWeight q m * S m) +
      ∑ i, ∑ m, Kane.maskWeight q m * centeredRow q c a V G i m := by
  have hm : (∑ m, selectorWeightDerivative q c m * V m) =
      c * ∑ i, ∑ m, Kane.maskWeight q m *
        (V (Function.update m i true) - V (Function.update m i false)) := by
    simpa only [selectorWeightDerivative,BernoulliSelectorAlgebra.massDerivative,
      BernoulliSelectorAlgebra.coordinateMassDerivative,BernoulliSelectorAlgebra.weightExcept] using
      BernoulliSelectorAlgebra.mass_derivative_regroup q c V
  simp only [centeredRow,hc,mul_zero,sub_zero,mul_add,Finset.sum_add_distrib]
  rw [hm,BernoulliSelectorAlgebra.retained_amplitude_regroup]
  simp only [Finset.mul_sum]
  rw [add_left_comm]
  congr 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro m _ <;> ring

def maskTrace (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) :=
  heatValue A s.bandwidth t (solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v))

def maskRows (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) :=
  pathGradient A s.bandwidth_pos hb ht hd t (maskInput s t z v)

theorem mask_solution_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    Continuous (fun r : ℝ × Vector p × ℝ =>
      solvedAt A s.bandwidth_pos hb ht hd r.1 (maskInput s r.1 r.2.1 r.2.2)) :=
  compose_time (f:=solvedAt A s.bandwidth_pos hb ht hd)
    (g:=fun r : ℝ × Vector p × ℝ => maskInput s r.1 r.2.1 r.2.2)
    (joint_solution A s.bandwidth_pos hb ht hd) (maskInput_continuous s)

theorem maskTrace_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskTrace s A hb ht hd r.1 r.2.1 r.2.2) :=
  compose_time (f:=heatValue A s.bandwidth) (heat_continuous A s.bandwidth_pos)
    (mask_solution_continuous s A hb ht hd)

theorem freeze_time {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ℝ → X → Y) (hc : Continuous (fun r : ℝ × X => F r.1 r.2)) (t : ℝ) :
    Continuous (F t) := hc.comp (continuous_const.prodMk continuous_id)

theorem maskRows_good (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    GoodRows (maskRows s A hb ht hd t) (1/s.bandwidth) := by
  have hl := s.bandwidth_pos
  refine ⟨?_,by positivity,?_⟩
  · have hc : Continuous (fun r : ℝ × Vector p × ℝ => maskRows s A hb ht hd r.1 r.2.1 r.2.2) := by
      apply _root_.continuous_pi
      intro i
      exact compose_time (f:=fun u y => faceDensity s.bandwidth (noise A u) y i)
        (joint_density A hl i) (mask_solution_continuous s A hb ht hd)
    exact freeze_time (fun t (q : Vector p × ℝ) => maskRows s A hb ht hd t q.1 q.2) hc t
  · intro z v u
    exact (gradValue_bound (noise A t) hl
      (solvedAt A hl hb ht hd t (maskInput s t z v)) (signs u)).trans
        (mul_le_mul_of_nonneg_left (signs_norm u) (by positivity))

theorem mask_split (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (m : Kane.Cube n) :
    maskMean μ ξ m (maskVelocity s A hb ht hd) t =
      maskMean μ ξ m (maskTrace s A hb ht hd) t +
      ∑ i, if m i then rowMean μ ξ (maskRows s A hb ht hd t) i m else 0 := by
  let W := maskRows s A hb ht hd t
  have hw := maskRows_good s A hb ht hd t
  let R := fun (i : Fin n) (q : Ω × ℝ) =>
    if m i then rowSlope W (maskObservationSum ξ m q.1) q.2 (ξ i q.1) else 0
  have hi (i : Fin n) : Integrable (R i) (μ.prod unitShift) := by
    cases he : m i
    · simp only [R,he,Bool.false_eq_true,ite_false]; exact integrable_zero _ _ _
    · simp only [R,he,ite_true]; exact slope_integrable h hw i m
  have eq (q : Ω × ℝ) : maskVelocity s A hb ht hd t (maskObservationSum ξ m q.1) q.2 =
      maskTrace s A hb ht hd t (maskObservationSum ξ m q.1) q.2 + ∑ i, R i q :=
    congrArg (fun a => maskTrace s A hb ht hd t (maskObservationSum ξ m q.1) q.2 + a)
      (slope_mask W (maskObservationSum ξ m q.1) q.2 ξ m q.1)
  have ht' := mask_integrable h m (g:=maskTrace s A hb ht hd) (maskTrace_continuous s A hb ht hd) t
  unfold maskMean
  simp_rw [eq]
  rw [integral_add ht' (integrable_finset_sum _ (fun i _ => hi i)),
    integral_finset_sum _ (fun i _ => hi i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases he : m i <;> simp [R,he,rowMean,W]

end SharpV9
