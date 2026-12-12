import SharpV9.Subexp
import RectangleCLTArxivV1.PolyhedralIntrinsicBounded
import RectangleCLTArxivV1.PolyhedralIntrinsicSubexponentialAllFaces

/-! V9 Corollary 3. The v1 projection and deletion of zero-variance faces
are unchanged. The estimates use the new width rate. -/
noncomputable section
namespace SharpV9.Poly
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

theorem bounded_positive {U : ℝ} (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] {p m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 1 ≤ m)
    (ξ : Fin n → Ω → Vector p) {δ : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose=covariance μ (sumVector ξ))
    (ν : Matrix (Fin m) (Fin p) ℝ) (σ : Vector m) (J : ℝ)
    (hσ : ∀ α, 0 < σ α) (hJ : 1 ≤ J)
    (hν : ∀ α, (∑ j, |ν α j|)≤J*σ α)
    (hvariance : ∀ α, dotProduct (ν α) ((covariance μ (sumVector ξ)).mulVec (ν α))=(σ α)^2) :
    let gP := projectedGaussianMean A (standardizedFaceMap ν σ)
    (polyhedralDistance μ (sumVector ξ) A ν ≤ U*
      min 1 ((J*δ)*gP*dimensionLog m)) ∧
    gP≤2*Real.sqrt (dimensionLog m) := by
  have hmom := relativeMomentBounds_of_envelope h
  have hr : RelativeFourthBudgets μ ξ (δ^2) :=
    ⟨sq_nonneg δ,hmom.fourth_upper,hmom.fresh_fourth_upper⟩
  let M := standardizedFaceMap ν σ
  let η := fun i ω => M.mulVec (ξ i ω)
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  obtain ⟨hη,_,hunit⟩ := standardizedProjection_inputs h hr ν σ J hσ hJ0 hν hvariance
  obtain ⟨C,hC⟩ := gaussian_factor_exists_of_boundedIndependent hη
  have hM := standardizedFaceMap_row_l1_le ν σ J hσ hν
  have hcov := covariance_projected_sum h M J hJ0 hM
  have hgram : C*C.transpose=M*(A*A.transpose)*M.transpose := by
    rw [hA]
    exact hC.trans hcov
  have hwidth := gaussianMaximumMean_projected M A C hgram
  have hd := polyhedralDistance_le_standardizedRectangleDistance μ (sumVector ξ) A C ν σ hσ hgram
  have hsum : sumVector η = fun ω => M.mulVec (sumVector ξ ω) :=
    funext (sumVector_mulVec M ξ)
  change polyhedralDistance μ (sumVector ξ) A ν≤rectangleDistance μ (fun ω => M.mulVec (sumVector ξ ω)) C at hd
  rw [←hsum] at hd
  have he := sharp μ η hη hm hunit C hC
  rw [hwidth] at he
  refine ⟨hd.trans he,?_⟩
  apply projectedGaussianMean_le_sqrt_dimension hm M A C hgram
  intro α
  rw [hC]
  exact hunit α

theorem bounded_faces {U : ℝ} (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] {p m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Fin n → Ω → Vector p) {δ : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose=covariance μ (sumVector ξ))
    (ν : Matrix (Fin m) (Fin p) ℝ) (J : ℝ) (hJ : 1 ≤ J) (hν : PolyhedralNormalBound A ν J) :
    let k := positivePolyhedralFaceCount A ν
    let gP := polyhedralIntrinsicWidth A ν
    (polyhedralDistance μ (sumVector ξ) A ν ≤ U*
      min 1 ((J*δ)*gP*dimensionLog k)) ∧
    gP≤2*Real.sqrt (dimensionLog k) := by
  have hL2 : ∀ j, MemLp (fun ω => sumVector ξ ω j) 2 μ := by
    apply memLp_sumVector_coordinate
    intro i j
    apply MemLp.of_bound (((measurable_pi_apply j).comp (h.measurable i)).aestronglyMeasurable) δ
    simpa only [Real.norm_eq_abs] using h.abs_coordinate_le i j
  have hc : ∀ j, (∫ ω, sumVector ξ ω j ∂μ)=0 := by
    apply integral_sumVector_coordinate_zero _ h.centered
    intro i j
    simpa only [pow_one] using
      integrable_coordinate_pow_of_bounded h.measurable h.abs_coordinate_le i j 1
  by_cases hk : positivePolyhedralFaceCount A ν=0
  · have hd := polyhedralDistance_zero_of_no_positive_faces μ (sumVector ξ) A hL2 hc hA ν hk
    have hg := polyhedralIntrinsicWidth_zero_of_no_positive_faces A ν hk
    simp only [hd,hg,zero_mul,mul_zero,min_eq_right (zero_le_one),le_refl,true_and]
    exact mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.sqrt_nonneg _)
  · have hpos : 1 ≤ positivePolyhedralFaceCount A ν := by omega
    have hd := polyhedralDistance_eq_positive_faces μ (sumVector ξ) A hL2 hc hA ν
    rw [hd]
    exact bounded_positive sharp μ hpos ξ h A hA
      (positivePolyhedralFaceNormals A ν) (positivePolyhedralFaceScale A ν) J
      (positivePolyhedralFaceScale_pos A ν) hJ hν.positive_faces
      (positivePolyhedralFace_variance_identity μ (sumVector ξ) A hA ν)

theorem orlicz_positive {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] {p m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 1 ≤ m) (hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) (K : ℝ)
    (h : Psi1IndependentHypotheses μ X K)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (normalizedObservationSum X))
    (ν : Matrix (Fin m) (Fin p) ℝ) (σ : Vector m) (J : ℝ)
    (hσ : ∀ α, 0 < σ α) (hJ : 1 ≤ J)
    (hν : ∀ α, (∑ j, |ν α j|) ≤ J*σ α)
    (hvariance : ∀ α, dotProduct (ν α)
      ((covariance μ (normalizedObservationSum X)).mulVec (ν α)) = (σ α)^2) :
    polyhedralDistance μ (normalizedObservationSum X) A ν ≤
      subexpCoefficient U * min 1
        (subexpRate n m (J*K)
          (projectedGaussianMean A (standardizedFaceMap ν σ))) := by
  let M := standardizedFaceMap ν σ
  have hM : ∀ α, (∑ j, |M α j|) ≤ J := standardizedFaceMap_row_l1_le ν σ J hσ hν
  let Y : Fin n → Ω → Vector m := fun i ω => M.mulVec (X i ω)
  have hY := subexponentialIndependent_projected (psi1_exponentialHypotheses_exact h) M J hJ hM
  have hcov : covariance μ (normalizedObservationSum Y) =
      M*covariance μ (normalizedObservationSum X)*M.transpose :=
    subexponential_projected_covariance (psi1_exponentialHypotheses_exact h) M
  have hunit : ∀ α, covariance μ (normalizedObservationSum Y) α α = 1 := by
    intro α
    rw [hcov]
    exact standardizedFaceMap_covariance_unit_diagonal ν σ _ hσ hvariance α
  obtain ⟨C,hC⟩ := gaussian_factor_exists_of_psi1 (psi1Independent_projected_exact h M J hJ hM)
  have hgram : C*C.transpose = M*(A*A.transpose)*M.transpose := by
    simpa only [hA] using hC.trans hcov
  have hd := polyhedralDistance_le_standardizedRectangleDistance μ
    (normalizedObservationSum X) A C ν σ hσ hgram
  have hsum : normalizedObservationSum Y = fun ω => M.mulVec (normalizedObservationSum X ω) :=
    normalizedObservationSum_mulVec M X
  rw [←hsum] at hd
  have hc := subexp_of_sharp hU sharp μ hm hn Y hY hunit C hC
  rw [gaussianMaximumMean_projected M A C hgram] at hc
  exact hd.trans hc

theorem orlicz_faces {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] {p m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) (K : ℝ)
    (h : Psi1IndependentHypotheses μ X K)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (normalizedObservationSum X))
    (ν : Matrix (Fin m) (Fin p) ℝ) (J : ℝ) (hJ : 1 ≤ J)
    (hν : PolyhedralNormalBound A ν J) :
    polyhedralDistance μ (normalizedObservationSum X) A ν ≤
      subexpCoefficient U * min 1
        (subexpRate n (positivePolyhedralFaceCount A ν) (J*K)
          (polyhedralIntrinsicWidth A ν)) := by
  have hExp := psi1_exponentialHypotheses_exact h
  have hL2 := normalizedObservationSum_coordinate_memLp_two hExp
  have hc := normalizedObservationSum_coordinate_centered hExp
  by_cases hk : positivePolyhedralFaceCount A ν=0
  · rw [polyhedralDistance_zero_of_no_positive_faces μ _ A hL2 hc hA ν hk,
      polyhedralIntrinsicWidth_zero_of_no_positive_faces A ν hk]
    simp [subexpRate]
  · rw [polyhedralDistance_eq_positive_faces μ _ A hL2 hc hA ν]
    have hm : 1 ≤ positivePolyhedralFaceCount A ν := by omega
    exact orlicz_positive hU sharp μ hm hn X K h A hA
      (positivePolyhedralFaceNormals A ν) (positivePolyhedralFaceScale A ν) J
      (positivePolyhedralFaceScale_pos A ν) hJ hν.positive_faces
      (positivePolyhedralFace_variance_identity μ _ A hA ν)

end SharpV9.Poly
