import SharpV9.RowTaylor

/-! A single matrix can be used for every independent replacement
observation. The identity below is pointwise in that matrix, so it
applies to both the Hessian and the curvature bound at a common point. -/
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

theorem signed_covariance (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (j k : Face p) :
    ∑ i, ∫ ω, signs (ξ i ω) j * signs (ξ i ω) k ∂μ =
      (factor A * (factor A).transpose) j k := by
  have he := congrArg (fun M => M j.1 k.1) hA
  change (A*A.transpose) j.1 k.1 = covariance μ (sumVector ξ) j.1 k.1 at he
  rw [h.covariance_sum,Matrix.mul_apply] at he
  rw [Matrix.mul_apply]
  cases hj : j.2 <;> cases hk : k.2 <;>
    simp only [signs,transpose_apply,factor_entry,normalDot,hj,hk,Bool.false_eq_true,
      ite_true,ite_false,neg_mul,mul_neg,neg_neg,integral_neg,Finset.sum_neg_distrib] <;>
    first | exact he.symm | exact congrArg Neg.neg he.symm

theorem signed_product_integrable (h : BoundedIndependentHypotheses μ ξ δ)
    (i : Fin n) (j k : Face p) :
    Integrable (fun ω => signs (ξ i ω) j * signs (ξ i ω) k) μ := by
  have hm (a : Face p) : Measurable (fun ω => signs (ξ i ω) a) :=
    (continuous_normalDot a).measurable.comp (h.measurable i)
  refine (integrable_const (δ*δ)).mono' ((hm j).mul (hm k)).aestronglyMeasurable ?_
  filter_upwards [h.bounded i] with ω hω
  have hb (a) := ((norm_le_pi_norm (signs (ξ i ω)) a).trans (signs_norm _)).trans hω
  rw [norm_mul]
  exact mul_le_mul (hb j) (hb k) (norm_nonneg _) h.delta_nonneg

theorem quad_integral (h : BoundedIndependentHypotheses μ ξ δ)
    (H : Matrix (Face p) (Face p) ℝ) (i : Fin n) :
    Integrable (fun ω => quad H (signs (ξ i ω))) μ ∧
    (∫ ω, quad H (signs (ξ i ω)) ∂μ) =
      ∑ j, ∑ k, H j k * ∫ ω, signs (ξ i ω) k * signs (ξ i ω) j ∂μ := by
  have he (ω : Ω) : quad H (signs (ξ i ω)) =
      ∑ j, ∑ k, H j k * (signs (ξ i ω) k * signs (ξ i ω) j) := by
    simp only [quad,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
  have hi (j k : Face p) : Integrable (fun ω =>
      H j k * (signs (ξ i ω) k * signs (ξ i ω) j)) μ :=
    (signed_product_integrable h i k j).const_mul _
  have hj (j) := integrable_finset_sum Finset.univ (fun k _ => hi j k)
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => hj j), ?_⟩
  rw [integral_finset_sum _ (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun k _ => hi j k)]
  simp only [integral_const_mul]

theorem common_trace (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (H : Matrix (Face p) (Face p) ℝ) :
    (∑ i, ∫ ω, quad H (signs (ξ i ω)) ∂μ) =
      (factor A * (factor A).transpose * H).trace := by
  simp_rw [fun i => (quad_integral h H i).2]
  rw [Finset.sum_comm,Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [←Finset.mul_sum,signed_covariance h A hA]

omit [IsProbabilityMeasure μ] in
theorem signed_unit (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (i : Face p) :
    (factor A * (factor A).transpose) i i = 1 := by
  have e : (A*A.transpose) i.1 i.1 = 1 := by rw [hA,hu]
  cases hi : i.2 <;>
    simpa only [Matrix.mul_apply,transpose_apply,factor_entry,normalDot,hi,Bool.false_eq_true,
      ite_true,ite_false,neg_mul_neg] using e
end SharpV9
