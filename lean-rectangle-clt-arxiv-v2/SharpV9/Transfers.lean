import SharpV9.Unconditional

/-! Apply the uniform comparison to normalized arrays, tails and all polyhedral projections. Each constant is chosen before the dimensions, arrays and faces. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

universe u

theorem corollary_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p n : ℕ} {X : Fin n → Ω → Vector p} {M : ℝ}
    (_h : BoundedIndependentHypotheses μ X M) (_hp : 1 ≤ p) (_hn : 1 ≤ n)
    (_ha : ∀ j, (1 / (n : ℝ)) * (∑ i, ∫ z, X i z j ^ 2 ∂μ) = 1)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (_hA : A * A.transpose = covariance μ (normalizedObservationSum X)),
    rectangleDistance μ (normalizedObservationSum X) A ≤ C *
      min 1 (M * gaussianMaximumMean A * dimensionLog p / Real.sqrt (n:ℝ)) := by
  obtain ⟨B,c,D,_,hc,hD,h⟩ := appendix_H1.{u}
  refine ⟨sharpConstant B c D,sharpConstant_pos B c D,?_⟩
  exact @corollary_one_of_H1.{u} _ _ _ hc hD h

theorem corollary_two :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p n : ℕ} (_hp : 1 ≤ p) (_hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) {K : ℝ}
    (_h : Psi1IndependentHypotheses μ X K)
    (_haverage : ∀ j, (1/(n:ℝ))*∑ i, ∫ z, X i z j ^ 2 ∂μ = 1)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (_hA : A*A.transpose = covariance μ (normalizedObservationSum X)),
    rectangleDistance μ (normalizedObservationSum X) A ≤ C *
      min 1 (subexpRate n p K (gaussianMaximumMean A)) := by
  obtain ⟨B,c,D,_,hc,hD,h⟩ := appendix_H1.{u}
  refine ⟨subexpCoefficient (sharpConstant B c D),zero_lt_one.trans_le (one_le_subexpCoefficient (sharpConstant_pos B c D)),?_⟩
  exact @corollary_two_of_H1.{u} _ _ _ hc hD h

theorem corollary_three_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {p m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Fin n → Ω → Vector p) {δ : ℝ}
    (_h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (_hA : A*A.transpose=covariance μ (sumVector ξ))
    (ν : Matrix (Fin m) (Fin p) ℝ) (J : ℝ) (_hJ : 1 ≤ J) (_hν : PolyhedralNormalBound A ν J),
    let k := positivePolyhedralFaceCount A ν
    let gP := polyhedralIntrinsicWidth A ν
    (polyhedralDistance μ (sumVector ξ) A ν ≤ C*
      min 1 ((J*δ)*gP*dimensionLog k)) ∧
    gP≤2*Real.sqrt (dimensionLog k) := by
  obtain ⟨U,hU,hs⟩ := sharp_bounded.{u}
  refine ⟨U,hU,?_⟩
  exact @Poly.bounded_faces.{u} _ hs

theorem corollary_three_orlicz :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {p m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (_hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) (K : ℝ)
    (_h : Psi1IndependentHypotheses μ X K)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (_hA : A*A.transpose = covariance μ (normalizedObservationSum X))
    (ν : Matrix (Fin m) (Fin p) ℝ) (J : ℝ) (_hJ : 1 ≤ J)
    (_hν : PolyhedralNormalBound A ν J),
    polyhedralDistance μ (normalizedObservationSum X) A ν ≤
      C * min 1
        (subexpRate n (positivePolyhedralFaceCount A ν) (J*K)
          (polyhedralIntrinsicWidth A ν)) := by
  obtain ⟨U,hU,hs⟩ := sharp_bounded.{u}
  refine ⟨subexpCoefficient U,zero_lt_one.trans_le (one_le_subexpCoefficient hU),?_⟩
  exact @Poly.orlicz_faces.{u} _ hU hs

theorem corollary_three_polynomial (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ Poly.FacesEnvelope.{u} q C ∧
      PolyhedralAllFacesFourthBound.{u} q C ∧ Poly.FacesCombined.{u} q C := by
  obtain ⟨U,hU,hs⟩ := sharp_bounded.{0}
  exact Poly.polynomial_faces hU hs q hq

end SharpV9
