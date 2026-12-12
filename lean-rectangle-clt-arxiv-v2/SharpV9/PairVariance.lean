import SharpV9.Bernstein

/-! Thinning scales the full covariance. Restriction to a group can only
reduce the second moment of a sum of signed coordinates. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

def facePair (j k : Face p) (x : Vector p) := signs x j + signs x k

theorem facePair_cont (j k : Face p) : Continuous (facePair j k) :=
  (continuous_normalDot j).add (continuous_normalDot k)

theorem facePair_sq (h : BoundedIndependentHypotheses μ ξ δ)
    (i : Fin n) (j k : Face p) :
    Integrable (fun w => facePair j k (ξ i w)^2) μ ∧
    (∫ w, facePair j k (ξ i w)^2 ∂μ) =
      (∫ w, signs (ξ i w) j * signs (ξ i w) j ∂μ) +
      2*(∫ w, signs (ξ i w) j * signs (ξ i w) k ∂μ) +
      (∫ w, signs (ξ i w) k * signs (ξ i w) k ∂μ) := by
  have he (w) : facePair j k (ξ i w)^2 =
      signs (ξ i w) j * signs (ξ i w) j + 2 * (signs (ξ i w) j * signs (ξ i w) k) +
      signs (ξ i w) k * signs (ξ i w) k := by unfold facePair; ring
  have a := signed_product_integrable h i j j
  have b := (signed_product_integrable h i j k).const_mul 2
  have c := signed_product_integrable h i k k
  simp_rw [he]
  refine ⟨(a.add b).add c,?_⟩
  have ab : Integrable (fun w => signs (ξ i w) j * signs (ξ i w) j +
      2 * (signs (ξ i w) j * signs (ξ i w) k)) μ := a.add b
  rw [integral_add ab c,integral_add a b,integral_const_mul]

theorem thinned_signed (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (j k : Face p) :
    ∑ i, ∫ a, signs (a i) j * signs (a i) k ∂bernoulliArrayLaw μ ξ t =
      (1-t)*corr A j k := by
  have ht1 : t ≤ 1 := by linarith [ht.2]
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 ht1
  have ht' := h.thinned t ht.1 ht1
  have hc := bernoulliArrayLaw_sum_covariance_of_bounded μ ξ h.measurable h.independent
    h.centered h.abs_coordinate_le t ht.1 ht1
  rw [← hA] at hc
  have he := congrArg (fun M => M j.1 k.1) hc
  change covariance _ (sumVector (fun i (a : Fin n → Vector p) => a i)) j.1 k.1 =
    (1-t)*(A*A.transpose) j.1 k.1 at he
  rw [ht'.covariance_sum,Matrix.mul_apply] at he
  rw [corr,Matrix.mul_apply]
  cases hj : j.2 <;> cases hk : k.2 <;>
    simp only [signs,Matrix.transpose_apply,factor_entry,normalDot,hj,hk,Bool.false_eq_true,
      ite_true,ite_false,neg_mul,mul_neg,neg_neg,integral_neg,Finset.sum_neg_distrib] <;>
    first | exact he | exact congrArg Neg.neg he

theorem group_pair_variance (h : BoundedIndependentHypotheses μ ξ δ)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (j k : Face p) :
    ∑ i, ∫ a, facePair j k (groupRows p g b i a)^2 ∂bernoulliArrayLaw μ ξ t ≤
      2*(1+corr A j k) := by
  have ht1 : t ≤ 1 := by linarith [ht.2]
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 ht1
  have ht' := h.thinned t ht.1 ht1
  have hd : ∀ i, corr A i i = 1 := signed_unit hu A hA
  calc
    _ ≤ ∑ i, ∫ a, facePair j k (a i)^2 ∂bernoulliArrayLaw μ ξ t := by
      apply Finset.sum_le_sum
      intro i _
      by_cases he : g i = b
      · simp only [groupRows,restrictRows,he,if_true,le_refl]
      · have h0 : facePair j k (0 : Vector p) = 0 := by simp [facePair, signs,normalDot]
        simp only [groupRows,restrictRows,he,if_false,h0,zero_pow (by decide : 2 ≠ 0),integral_zero]
        exact integral_nonneg fun _ => sq_nonneg _
    _ = (1-t)*(2*(1+corr A j k)) := by
      simp_rw [fun i => (facePair_sq ht' i j k).2,Finset.sum_add_distrib,←Finset.mul_sum,
        thinned_signed h A hA ht,hd]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by linarith [(corr_bounds A hd j k).1]) (by linarith [ht.1])
end SharpV9
