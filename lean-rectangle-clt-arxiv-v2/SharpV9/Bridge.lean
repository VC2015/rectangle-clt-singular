import SharpV9.Calibration
import SharpV9.Entropy
import RectangleCLTArxivV1.SupplementalGCapSeededComparison
import RectangleCLTArxivV1.IntrinsicDerivativeProposition

/-! The v1 probability laws and derivative estimates are unchanged.
The seeded setup and the cubic estimate here follow the public module
SupplementalGCapSeededComparison, with a different integration argument. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- This is the actual comparison of seeded laws conditional on the two
outer increments of Proposition H.1. No remainder bounds are assumed. -/
theorem seeded_of_outer
    {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (h : BoundedIndependentHypotheses μ ξ δ) (hδ : 0 < δ) (hp : 1 ≤ p)
    (hunit : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (s : FaceSmoother p) (hband : seededRestorationBandwidth*δ ≤ s.bandwidth)
    (hband16 : 16*δ ≤ s.bandwidth)
    {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 1 ≤ κ)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, IntrinsicRectangleConcentration
      (seededSplitBaseDistribution μ ξ A 0 (dimensionLog p*s.bandwidth^2) t) C₀ δ κ)
    (hδb : δ ≤ s.bandwidth) {E : ℝ}
    (outer : OuterIncrements
      (normalizedSeededExpectation s μ ξ A (dimensionLog p*s.bandwidth^2))
      s.bandwidth ((2*(p:ℝ))^3) E) :
    let L := dimensionLog p
    let ε := L*s.bandwidth^2
    |normalizedSeededExpectation s μ ξ A ε 1-normalizedSeededExpectation s μ ξ A ε 0| ≤
      2*E + 8*(capSeededComparisonConstant C₀*δ*(L*κ)) := by
  let L := dimensionLog p
  let ε := L*s.bandwidth^2
  have hh := s.bandwidth_pos
  have hL : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hκp : 0 < κ := zero_lt_one.trans_le hκ
  have hε : 0 < ε := mul_pos hLp (sq_pos_of_pos s.bandwidth_pos)
  let f := seededRescaledSmoother s ε hε.le
  let P := normalizedSeededExpectation s μ ξ A ε
  let D := fun t => -(t/(3*(seededNormalization ε)^3))*normalizedSeededCubicTerm s μ ξ A ε t+
    normalizedSeededFourthRemainder s μ ξ A ε hε.le t
  let C := capSeededComparisonConstant C₀
  let a := intrinsicSeededDerivativeConstant C₀*δ*(L*κ)
  have hCi := intrinsicSeededDerivativeConstant_pos hC₀
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) :=
    (continuousOn_seeded_test_expectation f μ ξ h.measurable A ε 0).congr
      (fun t ht => normalizedSeededExpectation_eq_seeded_test s μ ξ h.measurable A hε.le ht)
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (D t) t :=
    hasDerivAt_normalizedSeededExpectation s μ ξ h (relativeMomentBounds_of_envelope h) A hA hε.le ht
  have hCp := (capSeededComparisonConstant_pos hC₀).le
  have hpR : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  refine join_of_derivative_bounds hδ hδb hL hκ hpR hCp hε.le hP hD ?_ outer
  intro t ht
  have hx := (intrinsic_seeded_derivative_bounds μ ξ h (relativeMomentBounds_of_envelope h)
    hp hunit A hA s hband hC₀ hκp ht (hc t ht)).1
  have hfrac : a*t/(t+ε) ≤ a := (div_le_iff₀ (by linarith [ht.1] : 0<t+ε)).2 (by nlinarith [mul_nonneg ha hε.le])
  have hcub : |-(t/(3*(seededNormalization ε)^3))*normalizedSeededCubicTerm s μ ξ A ε t| ≤ a := by
    have hcx : |-(t/(3*(seededNormalization ε)^3))*normalizedSeededCubicTerm s μ ξ A ε t| ≤ a*t/(t+ε) := by
      simpa only [abs_mul,abs_neg,a] using hx
    exact hcx.trans hfrac
  have hfour := cap_normalizedSeededFourthRemainder_majorant μ ξ h hp hunit A hA s hband hband16 hC₀ hκp ht (hc t ht)
  have hsmall : a ≤ C*δ*(L*κ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
      (mul_nonneg hLp.le hκp.le)
  have hj := (abs_add _ _).trans (add_le_add (hcub.trans hsmall) hfour)
  unfold capMinimumMajorant at hj
  refine ⟨hj.trans (add_le_add le_rfl ?_),
    hj.trans (add_le_add le_rfl ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) (min_le_right _ _)) hCp)))⟩
  apply min_le_of_left_le
  exact le_of_eq (mul_div_assoc _ _ _)
end SharpV9
