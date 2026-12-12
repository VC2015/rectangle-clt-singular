import SharpV9.Main
import RectangleCLTArxivV1.TransfersBounded

/-! Adapted from the standardization arguments in TransfersBounded. -/
noncomputable section
namespace SharpV9
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u

def SharpBound (U : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (_h : BoundedIndependentHypotheses μ ξ δ) (_hp : 1 ≤ p)
    (_hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (_hA : A*A.transpose = covariance μ (sumVector ξ)),
    rectangleDistance μ (sumVector ξ) A ≤
      U * min 1 (δ*gaussianMaximumMean A*dimensionLog p)

theorem sharpBound_of_H1 {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (ent : EntropyIncrement.{u} B c D) : SharpBound.{u} (sharpConstant B c D) := by
  intro Ω _ p n μ _ ξ δ h hp hu A hA
  exact theorem_one_of_H1 hc hD ent μ ξ h hp hu A hA

theorem sharpConstant_pos (B c D : ℝ) : 0 < sharpConstant B c D := by
  unfold sharpConstant rateConst
  exact zero_lt_one.trans_le (le_max_left _ _)

theorem standardize {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (d : Vector p) (hd : ∀ j, (1 / 2 : ℝ) ≤ d j)
    (hvar : ∀ j, covariance μ (sumVector ξ) j j = (d j) ^ 2)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = covariance μ (sumVector ξ)) :
    rectangleDistance μ (sumVector ξ) A ≤ U *
      min 1 (4 * (δ * gaussianMaximumMean A * dimensionLog p)) := by
  obtain ⟨hs, hu, hf⟩ := bounded_standardization_data h d hd hvar A hA
  have hb := sharp μ (standardizedRows ξ d) hs hp hu
    (scaledFactor (fun j => (d j)⁻¹) A) hf
  have hg := gaussianMaximumMean_standardized_le A d hd
  have hL : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  have hrate :
      2 * δ * gaussianMaximumMean (scaledFactor (fun j => (d j)⁻¹) A) * dimensionLog p ≤
      4 * (δ * gaussianMaximumMean A * dimensionLog p) := by
    have hh := mul_le_mul_of_nonneg_right hg (mul_nonneg h.delta_nonneg hL)
    nlinarith only [hh]
  apply rectangleDistance_le
  intro R
  apply rectangleError_undo_standardization_le μ (sumVector ξ) d
    (fun j => lt_of_lt_of_le (by norm_num) (hd j)) A _ R
  intro Q
  have he := (rectangleError_le_rectangleDistance μ (sumVector (standardizedRows ξ d))
    (scaledFactor (fun j => (d j)⁻¹) A) Q).trans hb
  rw [sumVector_standardizedRows] at he
  exact he.trans (mul_le_mul_of_nonneg_left (min_le_min_left 1 hrate)
    hU.le)

/-- A positive marginal lower bound is enough for the width-dependent
bounded input used by the conditional truncation route. -/
theorem marginal {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hlower : ∀ j, (1 / 4 : ℝ) ≤ covariance μ (sumVector ξ) j j)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = covariance μ (sumVector ξ)) :
    rectangleDistance μ (sumVector ξ) A ≤ U *
      min 1 (4 * (δ * gaussianMaximumMean A * dimensionLog p)) := by
  let d : Vector p := fun j => Real.sqrt (covariance μ (sumVector ξ) j j)
  have hd (j : Fin p) : (1 / 2 : ℝ) ≤ d j := by
    have hs := Real.sqrt_le_sqrt (hlower j)
    have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
      norm_num
    simpa only [hquarter] using hs
  have hvar (j : Fin p) : covariance μ (sumVector ξ) j j = d j ^ 2 :=
    (Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hlower j))).symm
  exact standardize hU sharp μ ξ h hp d hd hvar A hA

end SharpV9
