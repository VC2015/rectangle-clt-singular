import RectangleCLTArxivV1.IntrinsicDerivativeProposition

/-! Proposition 1. The identities cover every nonnegative seed. The sharper
numerical bounds are only asserted at the calibrated seed, as in V9. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
set_option autoImplicit false
universe u

def DerivativeBounds (A₀ C : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p n : ℕ) [NeZero p] (ξ : Fin n → Ω → Vector p) (δ s₃ s₄ : ℝ),
    BoundedIndependentHypotheses μ ξ δ → RelativeMomentBounds μ ξ s₃ s₄ →
    (∀ j, covariance μ (sumVector ξ) j j = 1) →
    ∀ (A : Matrix (Fin p) (Fin p) ℝ), A*A.transpose = covariance μ (sumVector ξ) →
    let κ := intrinsicBoundaryCoefficient μ ξ A
    ∀ s : FaceSmoother p, s.faces = Finset.univ → A₀*δ ≤ s.bandwidth →
    (∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (directSlepianExpectation s μ ξ A)
        (-Real.sqrt (1-v)/4*directSlepianCubicTerm s μ ξ A v+
         directSlepianFourthRemainder s μ ξ A v) v ∧
      |directSlepianCubicTerm s μ ξ A v| ≤ C*s₃*κ/s.bandwidth^2 ∧
      |directSlepianFourthRemainder s μ ξ A v| ≤ C*s₄*κ/s.bandwidth^3) ∧
    (∀ (ε : ℝ) (hε : 0 ≤ ε), ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (normalizedSeededExpectation s μ ξ A ε)
        (-(t/(3*(1+ε)^(3/2 : ℝ)))*normalizedSeededCubicTerm s μ ξ A ε t+
          normalizedSeededFourthRemainder s μ ξ A ε hε t) t) ∧
    (dimensionLog p*s.bandwidth^2 < 1/4 →
      initializationDiscrepancy μ ξ A s.bandwidth s.bandwidth_pos ≤
        C*s₃*(dimensionLog p * κ)+C*s₄*(dimensionLog p * κ)/s.bandwidth ∧
      let ε := dimensionLog p*s.bandwidth^2
      let hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
      let hε : 0 ≤ ε := mul_nonneg (zero_le_one.trans (log_exp_mul_nat_ge_one hp)) (sq_nonneg _)
      ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (normalizedSeededExpectation s μ ξ A ε)
          (-(t/(3*(1+ε)^(3/2 : ℝ)))*normalizedSeededCubicTerm s μ ξ A ε t+
            normalizedSeededFourthRemainder s μ ξ A ε hε t) t ∧
        |t/(3*(1+ε)^(3/2 : ℝ))*normalizedSeededCubicTerm s μ ξ A ε t| ≤
          C*s₃*(dimensionLog p * κ)*t/(t+ε) ∧
        |normalizedSeededFourthRemainder s μ ξ A ε hε t| ≤
          C*s₄*(dimensionLog p * κ)/(s.bandwidth*(t+ε)))

theorem proposition_one :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ DerivativeBounds.{u} B C := by
  refine ⟨relativeDerivativeBandwidth, relativeDerivativeBandwidth_pos,
    intrinsicPropositionDerivativeConstant, intrinsicPropositionDerivativeConstant_pos, ?_⟩
  intro Ω _ μ _ p n _ ξ δ s₃ s₄ h hrel hunit A hA
  dsimp only
  intro s hf hw
  have hprev := intrinsic_derivative_proposition Ω μ p n ξ δ s₃ s₄ h hrel hunit A hA s hf hw
  refine ⟨?_,?_,hprev.2⟩
  · intro v hv
    exact ⟨hasDerivAt_directSlepianExpectation s μ ξ h A hA hv.1 hv.2,hprev.1 v hv⟩
  · intro ε hε t ht
    have hd := hasDerivAt_normalizedSeededExpectation s μ ξ h hrel A hA hε ht
    rwa [seededNormalization_cube_eq_rpow hε] at hd
end SharpV9
