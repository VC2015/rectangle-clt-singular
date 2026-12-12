import SharpV9.Polynomial
import RectangleCLTArxivV1.TransfersMain

/-! Reuse the v1 fourth-moment theorem with the sharpened envelope theorem. -/
noncomputable section
namespace SharpV9.Poly
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

theorem EnvelopeBound.mono {q C D : ℝ}
    (h : EnvelopeBound.{u} q C) (hCD : C ≤ D) : EnvelopeBound.{u} q D := by
  intro p n hp hn B hB Ω mΩ μ hprob X hX A hA
  exact (h p n hp hn B hB μ X hX A hA).trans (mul_le_mul_of_nonneg_right hCD
    (le_min zero_le_one (widthRate_nonneg hn hp (zero_le_one.trans hB)
      (gaussianMaximumMean_nonneg A) q)))

theorem common {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ EnvelopeBound.{u} q C ∧ PolynomialFourthBound.{u} q C := by
  obtain ⟨C, hC, hEnv⟩ := part_i.{u} hU sharp q hq
  obtain ⟨D, hD, hFourth⟩ := theorem_2_ii_intrinsic.{u} q hq
  exact ⟨max C D, hC.trans_le (le_max_left _ _),
    hEnv.mono (le_max_left _ _), hFourth.mono (le_max_right _ _)⟩

def CombinedBound (q C : ℝ) : Prop :=
  ∀ (p n : ℕ), 1 ≤ p → 1 ≤ n → ∀ B : ℝ, 1 ≤ B →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vector p), PolynomialFourthHypotheses μ X q B →
  ∀ (A : Matrix (Fin p) (Fin p) ℝ),
    A * A.transpose = covariance μ (normalizedObservationSum X) →
    rectangleDistance μ (normalizedObservationSum X) A ≤ C * min 1
      (min (widthRate n p B q (gaussianMaximumMean A))
        (polynomialFourthWidthRate n p B q (gaussianMaximumMean A)))

/-- One common positive coefficient proves both assertions and their
smaller-rate consequence. Its quantifier precedes every probability model. -/
theorem theorem_two_of_sharp {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ EnvelopeBound.{u} q C ∧
      PolynomialFourthBound.{u} q C ∧ CombinedBound.{u} q C := by
  obtain ⟨C, hC, hEnv, hFourth⟩ := common.{u} hU sharp q hq
  refine ⟨C, hC, hEnv, hFourth, ?_⟩
  intro p n hp hn B hB Ω mΩ μ hprob X hX A hA
  exact le_common_capped_min_of_two
    (hEnv p n hp hn B hB μ X hX.toPolynomialEnvelopeHypotheses A hA)
    (hFourth p n hp hn B hB μ X hX A hA)

theorem theorem_two_of_H1 {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (ent : EntropyIncrement.{0} B c D) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ EnvelopeBound.{u} q C ∧
      PolynomialFourthBound.{u} q C ∧ CombinedBound.{u} q C :=
  theorem_two_of_sharp (sharpConstant_pos B c D) (sharpBound_of_H1 hc hD ent) q hq

end SharpV9.Poly
