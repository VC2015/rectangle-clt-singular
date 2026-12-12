import SharpV9.Drift

/-! The field in the second identity is the gradient of the total
face density evaluated at the solution, before applying its Jacobian. -/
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

def totalGradient (ℓ : ℝ) (ν : Measure (Faces p)) (y : Faces p) : Faces p :=
  fun j => ∑ i, faceHessian ℓ ν y i j

theorem totalGradient_dot (ℓ : ℝ) (ν : Measure (Faces p)) (y v : Faces p) :
    (∑ j, totalGradient ℓ ν y j * v j) = ∑ i, (faceHessian ℓ ν y *ᵥ v) i := by
  simp only [totalGradient,Finset.sum_mul,Matrix.mulVec,dotProduct]
  rw [Finset.sum_comm]

theorem totalGradient_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν] {ℓ : ℝ}
    (hl : 0 < ℓ) (y v : Faces p) :
    HasDerivAt (fun r => totalDensity ℓ ν (scoreLine y v r))
      (∑ j, totalGradient ℓ ν y j * v j) 0 := by
  rw [totalGradient_dot,faceHessian_action ν hl]
  apply HasDerivAt.sum
  intro i _
  simpa only [show scoreLine y v 0 = y by simp [scoreLine]] using density_deriv ν hl y v 0 i

theorem totalGradient_bound (ν : Measure (Faces p)) [IsProbabilityMeasure ν] {ℓ : ℝ}
    (hl : 0 < ℓ) (y v : Faces p) :
    |∑ j, totalGradient ℓ ν y j * v j| ≤ (1/ℓ)*(3*‖v‖/ℓ) := by
  rw [totalGradient_dot]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hessian_bound ν hl y v i)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (total_bound ν hl y) (by positivity)

theorem totalGradient_continuous (A : Matrix (Fin p) (Fin p) ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    Continuous (fun r : ℝ × Faces p => totalGradient ℓ (noise A r.1) r.2) := by
  apply _root_.continuous_pi
  intro j
  apply continuous_finset_sum
  intro i _
  exact noise_continuous A (weightAction_continuous ℓ (Pi.single j 1) i)
    (fun x => weightAction_norm hl x (Pi.single j 1) i)

def driftField (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) (x : Faces p) :=
  totalGradient s.bandwidth (noise A t) (solvedAt A s.bandwidth_pos hb ht hd t x)

def pullRows (s : FaceSmoother p) (t : ℝ) (V : Faces p → Faces p) (z : Vector p) (v : ℝ) :=
  V (maskInput s t z v)

theorem drift_good (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    GoodRows (pullRows s t (driftField s A hb ht hd t)) (3/s.bandwidth^2) := by
  have hl := s.bandwidth_pos
  refine ⟨?_,by positivity,?_⟩
  · have hc : Continuous (fun r : ℝ × Vector p × ℝ =>
        pullRows s r.1 (driftField s A hb ht hd r.1) r.2.1 r.2.2) :=
      compose_time (f:=fun u => totalGradient s.bandwidth (noise A u))
        (totalGradient_continuous A hl) (mask_solution_continuous s A hb ht hd)
    exact freeze_time (fun t (q : Vector p × ℝ) =>
      pullRows s t (driftField s A hb ht hd t) q.1 q.2) hc t
  · intro z v u
    rw [Real.norm_eq_abs]
    apply (totalGradient_bound (noise A t) hl
      (solvedAt A hl hb ht hd t (maskInput s t z v)) (signs u)).trans
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (signs_norm u) (by norm_num : (0:ℝ) ≤ 3)) hl.le)
      (by positivity : 0 ≤ 1/s.bandwidth)).trans
    exact le_of_eq (by ring)

end SharpV9
