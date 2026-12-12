import SharpV9.DensityHessian

/-! We prove the upper energy estimate before convolution. A free vector
of coefficients will later be chosen to be the scores of the smoothed law. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem share_variance (ℓ : ℝ) (x v : Faces p) :
    (meanShift ℓ x v)^2 ≤ meanShift ℓ x (v*v) := by
  let B := meanShift ℓ x v
  have hs : ∀ i, 0 ≤ share ℓ x i := fun i =>
    mul_nonneg (Real.exp_pos _).le (logistic_bounds ℓ x).1.le
  have hh : 0 ≤ ∑ i, share ℓ x i * (v i-B)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hs _) (sq_nonneg _)
  have he : (∑ i, share ℓ x i * (v i-B)^2) =
      meanShift ℓ x (v*v) - 2*B*meanShift ℓ x v + (∑ i, share ℓ x i)*B^2 := by
    simp only [meanShift,Pi.mul_apply,Finset.mul_sum,Finset.sum_mul,
      ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he,share_total] at hh
  unfold B at hh
  linarith only [hh,mul_nonneg (logistic_bounds ℓ x).1.le (sq_nonneg (meanShift ℓ x v))]

theorem face_cost (ℓ : ℝ) (x v : Faces p) (i : Face p) (b : ℝ) :
    4*b*(rawScore ℓ x v i)-2*b^2 -
      (rawScore ℓ x v i * rawScore ℓ x v i - 2*shareCov ℓ x v v) ≤
      2*(v i)^2 + 10*meanShift ℓ x (v*v) := by
  have h := sq_nonneg (b-rawScore ℓ x v i)
  unfold rawScore shareCov at *
  linarith only [h,sq_nonneg (v i + 2*meanShift ℓ x v),share_variance ℓ x v,
    sq_nonneg (meanShift ℓ x v)]

def rawEnergy (ℓ : ℝ) (x v a : Faces p) (i : Face p) :=
  4*a i*weightAction ℓ x v i - 2*(a i)^2*weight ℓ x i - weightSecond ℓ x v v i

theorem raw_energy_le (hl : 0 < ℓ) (x v a : Faces p) (i : Face p) :
    rawEnergy ℓ x v a i ≤
      1/ℓ^2 * weight ℓ x i * (2*(v i)^2 + 10*meanShift ℓ x (v*v)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (face_cost ℓ x v i (ℓ*a i))
    (mul_nonneg (by positivity : 0 ≤ 1/ℓ^2) (weight_bounds hl x i).1.le))
  apply le_of_eq
  unfold rawEnergy weightSecond weightAction rawScore
  field_simp
  ring

theorem weight_moment (hl : 0 < ℓ) (x v : Faces p) :
    (∑ i, weight ℓ x i) * meanShift ℓ x (v*v) ≤ ∑ i, weight ℓ x i * (v i)^2 := by
  rw [weight_sum,rateSum]
  have h := (logistic_bounds ℓ x).1
  have h1 : 0 ≤ meanShift ℓ x (v*v) :=
    (sq_nonneg _).trans (share_variance ℓ x v)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right h.le (show 1-logistic ℓ x ≤ 1 by linarith)) hl.le) h1).trans_eq
  rw [meanShift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply,weight,share]
  ring

theorem raw_energy_sum (hl : 0 < ℓ) (x v a : Faces p) :
    (∑ i, rawEnergy ℓ x v a i) ≤ 12/ℓ^2 * ∑ i, weight ℓ x i * (v i)^2 := by
  apply (Finset.sum_le_sum (fun i _ => raw_energy_le hl x v a i)).trans
  simp_rw [mul_assoc (1/ℓ^2),←Finset.mul_sum]
  rw [show 12/ℓ^2 = 1/ℓ^2 * 12 by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he (i) : weight ℓ x i * (2*(v i)^2 + 10*meanShift ℓ x (v*v)) =
      2*(weight ℓ x i*(v i)^2) + 10*(weight ℓ x i * meanShift ℓ x (v*v)) := by ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  linarith only [weight_moment hl x v]
end SharpV9
