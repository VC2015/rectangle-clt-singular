import SharpV9.Entropy
import SharpV9.Subexp
import RectangleCLTArxivV1.GaussianMaximumCap

noncomputable section
namespace SharpV9
open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

/-- The two signed comparisons in Appendix H are sufficient, including when
the outer intervals overlap. This does not assume a bound on the middle. -/
def EntropyPaths (B c D : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
    (∀ j, covariance μ (sumVector ξ) j j = 1) →
    ∀ A : Matrix (Fin p) (Fin p) ℝ, A * A.transpose = covariance μ (sumVector ξ) →
    ∀ s : FaceSmoother p, s.faces = Finset.univ →
    B*δ ≤ s.bandwidth → s.bandwidth*dimensionLog p ≤ c →
    SignedComparisons (normalizedSeededExpectation s μ ξ A (dimensionLog p*s.bandwidth^2))
      s.bandwidth ((2*(p:ℝ))^3) (D*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p)

theorem H1_of_paths {B c D : ℝ} (paths : EntropyPaths.{u} B c D) :
    EntropyIncrement.{u} B c (3*D) := by
  intro Ω _ p n μ _ ξ δ h hp hu A hA s hf hb hs
  simpa only [mul_assoc] using (paths μ ξ h hp hu A hA s hf hb hs).outer

theorem sharp_of_paths {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (paths : EntropyPaths.{u} B c D) :
    SharpBound.{u} (sharpConstant B c (3*D)) :=
  sharpBound_of_H1 hc (by positivity) (H1_of_paths paths)

theorem dimension_of_H1 {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (ent : EntropyIncrement.{u} B c D)
    {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ)) :
    rectangleDistance μ (sumVector ξ) A ≤
      2*sharpConstant B c D * min 1 (δ * dimensionLog p ^ (3/2 : ℝ)) := by
  have hg := gaussianMaximumMean_le_of_diagonal_le hp A zero_le_one
    (fun j => by rw [hA,hu j])
  rw [one_mul] at hg
  have hl : 0 < dimensionLog p := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hrate : δ*gaussianMaximumMean A*dimensionLog p ≤ 2*(δ*dimensionLog p ^ (3/2:ℝ)) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hl, Real.rpow_one, ← Real.sqrt_eq_rpow]
    linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg h.delta_nonneg hl.le)]
  apply (theorem_one_of_H1 hc hD ent μ ξ h hp hu A hA).trans
  rw [mul_comm (2:ℝ), mul_assoc (sharpConstant B c D) 2, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (min_le_min (by norm_num) hrate) (sharpConstant_pos B c D).le

theorem corollary_two_of_H1 {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (ent : EntropyIncrement.{u} B c D)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) {K : ℝ}
    (h : Psi1IndependentHypotheses μ X K)
    (haverage : ∀ j, (1/(n:ℝ))*∑ i, ∫ ω, X i ω j ^ 2 ∂μ = 1)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (normalizedObservationSum X)) :
    rectangleDistance μ (normalizedObservationSum X) A ≤ subexpCoefficient (sharpConstant B c D) *
      min 1 (subexpRate n p K (gaussianMaximumMean A)) :=
  corollary_two_of_sharp (sharpConstant_pos B c D) (sharpBound_of_H1 hc hD ent)
    μ hp hn X h haverage A hA
end SharpV9
