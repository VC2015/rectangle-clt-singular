import SharpV9.Combined
import RectangleCLTArxivV1.PolyhedralIntrinsicPolynomial

/-! The projected envelope uses JB. The projected fourth moment uses J²B. -/
noncomputable section
namespace SharpV9.Poly
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def ProjectedEnvelope (q C : ℝ) : Prop :=
  ∀ (p m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ B : ℝ, 1 ≤ B →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vector p), PolynomialEnvelopeHypotheses μ X q B →
  ∀ (A : Matrix (Fin p) (Fin p) ℝ), A*A.transpose=covariance μ (normalizedObservationSum X) →
  ∀ (ν : Matrix (Fin m) (Fin p) ℝ) (σ : Vector m) (J : ℝ),
    (∀ α, 0 < σ α) → 1 ≤ J → (∀ α, (∑ j, |ν α j|)≤J*σ α) →
    (∀ α, dotProduct (ν α) ((covariance μ (normalizedObservationSum X)).mulVec (ν α))=(σ α)^2) →
    polyhedralDistance μ (normalizedObservationSum X) A ν ≤ C*
      min 1 (widthRate n m (J*B) q
        (projectedGaussianMean A (standardizedFaceMap ν σ)))

theorem polynomial_positive {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ProjectedEnvelope.{u} q C ∧
      PolyhedralPolynomialFourthBound.{u} q C := by
  obtain ⟨C,hC,hEnv,hFourth⟩ := common.{u} hU sharp q hq
  refine ⟨C,hC,?_,?_⟩
  · intro p m n hm hn B hB Ω mΩ μ hprob X hX A hA ν σ J hσ hJ hν hvariance
    obtain ⟨hY,D,hD,hwidth,hd⟩ := polynomialPolyhedralEnvelope_inputs μ X hq hB hX A hA ν σ J hσ hJ hν hvariance
    have hJB : 1 ≤ J*B := hJ.trans (le_mul_of_one_le_right (zero_le_one.trans hJ) hB)
    have hh := hEnv m n hm hn (J*B) hJB μ _ hY D hD
    rw [hwidth] at hh
    exact hd.trans hh
  · intro p m n hm hn B hB Ω mΩ μ hprob X hX A hA ν σ J hσ hJ hν hvariance
    let M := standardizedFaceMap ν σ
    let Y := fun i ω => M.mulVec (X i ω)
    have hM := standardizedFaceMap_row_l1_le ν σ J hσ hν
    have hunit := standardizedFaceMap_covariance_unit_diagonal ν σ
      (covariance μ (normalizedObservationSum X)) hσ hvariance
    have hY := hX.projected hq (zero_le_one.trans hB) M hJ hM hunit
    obtain ⟨_,D,hD,hwidth,hd⟩ := polynomialPolyhedralEnvelope_inputs μ X hq hB hX.toPolynomialEnvelopeHypotheses A hA ν σ J hσ hJ hν hvariance
    have hJJB : 1 ≤ J^2*B := (one_le_pow₀ hJ).trans (le_mul_of_one_le_right (sq_nonneg J) hB)
    have hh := hFourth m n hm hn (J^2*B) hJJB μ Y hY D hD
    rw [hwidth] at hh
    exact hd.trans hh


def FacesEnvelope (q C : ℝ) : Prop :=
  ∀ (p m n : ℕ), 1 ≤ n → ∀ B : ℝ, 1 ≤ B →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vector p), PolynomialEnvelopeHypotheses μ X q B →
  ∀ (A : Matrix (Fin p) (Fin p) ℝ), A*A.transpose=covariance μ (normalizedObservationSum X) →
  ∀ (ν : Matrix (Fin m) (Fin p) ℝ) (J : ℝ), 1 ≤ J → PolyhedralNormalBound A ν J →
    polyhedralDistance μ (normalizedObservationSum X) A ν ≤ C*
      min 1 (widthRate n (positivePolyhedralFaceCount A ν) (J*B) q
        (polyhedralIntrinsicWidth A ν))

def FacesCombined (q C : ℝ) : Prop :=
  ∀ (p m n : ℕ), 1 ≤ n → ∀ B : ℝ, 1 ≤ B →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vector p), PolynomialFourthHypotheses μ X q B →
  ∀ (A : Matrix (Fin p) (Fin p) ℝ), A*A.transpose=covariance μ (normalizedObservationSum X) →
  ∀ (ν : Matrix (Fin m) (Fin p) ℝ) (J : ℝ), 1 ≤ J → PolyhedralNormalBound A ν J →
    polyhedralDistance μ (normalizedObservationSum X) A ν ≤ C*min 1
      (min (widthRate n (positivePolyhedralFaceCount A ν) (J*B) q
        (polyhedralIntrinsicWidth A ν))
      (polynomialFourthWidthRate n (positivePolyhedralFaceCount A ν) (J^2*B) q
        (polyhedralIntrinsicWidth A ν)))


theorem polynomial_faces {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ FacesEnvelope.{u} q C ∧
      PolyhedralAllFacesFourthBound.{u} q C ∧ FacesCombined.{u} q C := by
  obtain ⟨C,hC,hEnv,hFourth⟩ := polynomial_positive.{u} hU sharp q hq
  have hEnvAll : FacesEnvelope.{u} q C := by
    intro p m n hn B hB Ω mΩ μ hprob X hX A hA ν J hJ hν
    obtain ⟨hL2,hc⟩ := hX.normalized_sum_L2_centered hq
    by_cases hk : positivePolyhedralFaceCount A ν=0
    · have hd := polyhedralDistance_zero_of_no_positive_faces μ (normalizedObservationSum X) A hL2 hc hA ν hk
      have hg := polyhedralIntrinsicWidth_zero_of_no_positive_faces A ν hk
      simp [hd,hg,widthRate]
    · have hpos : 1 ≤ positivePolyhedralFaceCount A ν := by omega
      rw [polyhedralDistance_eq_positive_faces μ (normalizedObservationSum X) A hL2 hc hA ν]
      exact hEnv p (positivePolyhedralFaceCount A ν) n hpos hn B hB μ X hX A hA
        (positivePolyhedralFaceNormals A ν) (positivePolyhedralFaceScale A ν) J
        (positivePolyhedralFaceScale_pos A ν) hJ hν.positive_faces
        (positivePolyhedralFace_variance_identity μ (normalizedObservationSum X) A hA ν)
  have hFourthAll : PolyhedralAllFacesFourthBound.{u} q C := by
    intro p m n hn B hB Ω mΩ μ hprob X hX A hA ν J hJ hν
    obtain ⟨hL2,hc⟩ := hX.toPolynomialEnvelopeHypotheses.normalized_sum_L2_centered hq
    by_cases hk : positivePolyhedralFaceCount A ν=0
    · have hd := polyhedralDistance_zero_of_no_positive_faces μ (normalizedObservationSum X) A hL2 hc hA ν hk
      have hg := polyhedralIntrinsicWidth_zero_of_no_positive_faces A ν hk
      simp [hd,hg,polynomialFourthWidthRate]
    · have hpos : 1 ≤ positivePolyhedralFaceCount A ν := by omega
      rw [polyhedralDistance_eq_positive_faces μ (normalizedObservationSum X) A hL2 hc hA ν]
      exact hFourth p (positivePolyhedralFaceCount A ν) n hpos hn B hB μ X hX A hA
        (positivePolyhedralFaceNormals A ν) (positivePolyhedralFaceScale A ν) J
        (positivePolyhedralFaceScale_pos A ν) hJ hν.positive_faces
        (positivePolyhedralFace_variance_identity μ (normalizedObservationSum X) A hA ν)
  refine ⟨C,hC,hEnvAll,hFourthAll,?_⟩
  intro p m n hn B hB Ω mΩ μ hprob X hX A hA ν J hJ hν
  exact le_common_capped_min_of_two
    (hEnvAll p m n hn B hB μ X hX.toPolynomialEnvelopeHypotheses A hA ν J hJ hν)
    (hFourthAll p m n hn B hB μ X hX A hA ν J hJ hν)

end SharpV9.Poly
