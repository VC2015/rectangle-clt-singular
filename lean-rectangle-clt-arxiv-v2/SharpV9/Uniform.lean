import SharpV9.Endpoints
import SharpV9.Projection
import SharpV9.ProjectionMoments

/-! The precise remaining target and the two simultaneous bounds of V9
Theorem 1. Constants are chosen before the dimensions and probability law. -/
noncomputable section
namespace SharpV9
open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
set_option autoImplicit false
universe u

/-- The missing uniform outer-interval assertion, specialized to the full
face family. No instance or proof of this proposition is postulated. -/
def H1Target : Prop :=
  ∃ B c D : ℝ, 8 ≤ B ∧ 0 < c ∧ 0 ≤ D ∧ EntropyIncrement.{u} B c D

def UnrestrictedCLT : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
    (∀ j, covariance μ (sumVector ξ) j j = 1) →
    ∀ A : Matrix (Fin p) (Fin p) ℝ, A*A.transpose = covariance μ (sumVector ξ) →
      rectangleDistance μ (sumVector ξ) A ≤
        C * min 1 (δ*gaussianMaximumMean A*dimensionLog p) ∧
      rectangleDistance μ (sumVector ξ) A ≤
        C * min 1 (δ*dimensionLog p^(3/2 : ℝ))

theorem unrestricted_of_H1 : H1Target.{u} → UnrestrictedCLT.{u} := by
  rintro ⟨B,c,D,_,hc,hD,h⟩
  have hC := sharpConstant_pos B c D
  refine ⟨2*sharpConstant B c D, by positivity, ?_⟩
  intro Ω _ p n μ _ ξ δ hb hp hu A hA
  have hn := mul_nonneg (mul_nonneg hb.delta_nonneg (gaussianMaximumMean_nonneg A))
    (show 0 ≤ dimensionLog p from zero_le_one.trans (log_exp_mul_nat_ge_one hp))
  exact ⟨(theorem_one_of_H1 hc hD h μ ξ hb hp hu A hA).trans
    (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one hn)),
    dimension_of_H1 hc hD h μ ξ hb hp hu A hA⟩

theorem polynomial_of_H1 (h : H1Target.{0}) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ Poly.EnvelopeBound.{u} q C ∧
      PolynomialFourthBound.{u} q C ∧ Poly.CombinedBound.{u} q C := by
  obtain ⟨_,_,_,_,hc,hD,ent⟩ := h
  exact Poly.theorem_two_of_H1 hc hD ent q hq
end SharpV9
