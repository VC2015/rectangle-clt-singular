import SharpV9.Standardize
import RectangleCLTArxivV1.SubexponentialIntrinsicMain

/-! Adapted from the clipping argument in SubexponentialIntrinsicMain. -/
noncomputable section
namespace SharpV9
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u

def subexpRate (n p : ℕ) (K g : ℝ) : ℝ :=
  subexponentialScale n K * g * dimensionLog p

def subexpCoefficient (U : ℝ) : ℝ :=
  32 * U + 200 * max 1 (1 / Real.sqrt (2 / Real.pi))

theorem one_le_subexpCoefficient {U : ℝ} (hU : 0 < U) : 1 ≤ subexpCoefficient U := by
  have h := hU
  have hK : 1 ≤ max 1 (1 / Real.sqrt (2 / Real.pi)) := le_max_left _ _
  unfold subexpCoefficient
  linarith

theorem subexp_of_sharp {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) {K : ℝ}
    (h : SubexponentialIndependentHypotheses μ X K)
    (hunit : ∀ j, covariance μ (normalizedObservationSum X) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = covariance μ (normalizedObservationSum X)) :
    rectangleDistance μ (normalizedObservationSum X) A ≤ subexpCoefficient U *
      min 1 (subexpRate n p K (gaussianMaximumMean A)) := by
  let b := subexponentialScale n K
  let L := dimensionLog p
  let g := gaussianMaximumMean A
  let R := subexpRate n p K g
  let κ := max 1 (1 / Real.sqrt (2 / Real.pi))
  have hbpos : 0 < b := subexponentialScale_pos hn h.one_le_scale
  have hL1 : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hg : 0 ≤ g := gaussianMaximumMean_nonneg A
  have hκ : 1 ≤ κ := le_max_left _ _
  have hdiag (j : Fin p) : (A*A.transpose) j j = 1 := by rw [hA,hunit j]
  have hglow := sqrt_two_div_pi_le_gaussianMaximumMean hp A hdiag
  have hk : 0 < Real.sqrt (2 / Real.pi) := by positivity
  have hκg : 1 ≤ κ*g := by
    have hh := mul_le_mul_of_nonneg_left hglow (one_div_nonneg.mpr hk.le)
    rw [one_div_mul_cancel hk.ne'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg)
  have hbase : b*g ≤ R := le_mul_of_one_le_right (mul_nonneg hbpos.le hg) hL1
  have hR : 0 ≤ R := (mul_nonneg hbpos.le hg).trans hbase
  have hC : 1 ≤ subexpCoefficient U := one_le_subexpCoefficient hU
  have hraw : rectangleDistance μ (normalizedObservationSum X) A ≤
      subexpCoefficient U * R := by
    by_cases hb : b < 1/16
    · let u := 4 * dimensionLog n
      let ξ := normalizedClippedRows μ X (K*u)
      let W := sumVector ξ
      let d : Vector p := fun j => Real.sqrt (covariance μ W j j)
      have hK : 0 ≤ K := zero_le_one.trans h.one_le_scale
      have hu : 0 ≤ u := mul_nonneg (by norm_num)
        (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
      have hδ : 2*(K*u)/Real.sqrt (n:ℝ) = 8*b := by dsimp [u,b,subexponentialScale]; ring
      have hbnd : BoundedIndependentHypotheses μ ξ (8*b) := by
        rw [←hδ]
        exact normalizedClippedRows_boundedHypotheses h.measurable h.independent (mul_nonneg hK hu)
      obtain ⟨AT,hAT⟩ := gaussian_factor_exists_of_boundedIndependent hbnd
      have he : -(4 * dimensionLog n)/2 = -2 * dimensionLog n := by ring
      have hsmall : 2*K*Real.exp (-u/2) ≤ 1/2 := by
        simpa only [u,he,subexponentialResidualSD,subexponentialTailFactor] using
          subexponentialResidualSD_le_half hn hK hb
      have hd (j : Fin p) : (1/2:ℝ) ≤ d j :=
        clipped_standardDeviation_ge_half h hu hn hunit hsmall j
      have hvar (j : Fin p) : covariance μ W j j = (d j)^2 := by
        have hn0 : 0 ≤ covariance μ W j j := by
          rw [←hAT,Matrix.mul_apply]
          exact Finset.sum_nonneg fun k _ => by
            simpa only [Matrix.transpose_apply,←pow_two] using sq_nonneg (AT j k)
        exact (Real.sq_sqrt hn0).symm
      have hwidth : gaussianMaximumMean AT ≤ g := gaussianMaximumMean_clipped_le h hu A AT hA hAT
      have hcompare (S : Rect p) : rectangleError μ W AT S ≤
          (32*U)*R := by
        have hc := (rectangleError_le_rectangleDistance μ W AT S).trans
          (standardize hU sharp μ ξ hbnd hp d hd hvar AT hAT)
        have hrr : 4*(8*b*gaussianMaximumMean AT*L) ≤ 32*R := by
          have hh' := mul_le_mul_of_nonneg_left hwidth (show 0 ≤ 32*b*L by positivity)
          change _ ≤ 32*(b*g*L)
          linarith only [hh']
        have hc' := hc.trans (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) _) hU.le)
        exact hc'.trans (by nlinarith [mul_le_mul_of_nonneg_left hrr hU.le])
      apply rectangleDistance_le
      intro S
      have ht := subexponential_clipping_reduction_intrinsic h hp hn hunit A AT hA hAT hcompare S
      have ht' : rectangleError μ (normalizedObservationSum X) A S ≤
          (32*U)*R +
          2*(printedResidualRadius n p K + subexponentialGaussianRadius n p K)*g+1/(n:ℝ) := by
        simpa only [residualCouplingRadius,gaussianCouplingRadius,subexponentialResidualRadius,
          subexponentialGaussianRadius,subexponentialResidualSD,subexponentialTailFactor,
          subexponentialUnionLog,he,g] using ht
      have hradii : printedResidualRadius n p K+subexponentialGaussianRadius n p K ≤ 58*b*L :=
        (add_le_add_right (printedResidualRadius_le_archive hn hp hK) _).trans
          (subexponential_radii_le hn hp hK)
      have hrad := mul_le_mul_of_nonneg_right hradii (show 0 ≤ 2*g by positivity)
      have hprob : 1/(n:ℝ) ≤ b := by
        exact (div_le_div_of_nonneg_right h.one_le_scale (Nat.cast_nonneg n)).trans
          (quotient_le_subexponentialScale hn hK)
      have hbR : b ≤ κ*R := by
        have hh := mul_le_mul_of_nonneg_left hκg hbpos.le
        have hh' := mul_le_mul_of_nonneg_left hbase (show 0 ≤ κ by positivity)
        nlinarith
      have hbr : b*g*L ≤ R := le_rfl
      have hrr : 2*(printedResidualRadius n p K+subexponentialGaussianRadius n p K)*g ≤ 116*R := by
        nlinarith only [hrad,mul_le_mul_of_nonneg_left hbr (by norm_num : (0:ℝ) ≤ 116)]
      change _ ≤ (32*U+200*κ)*R
      nlinarith [mul_nonneg (sub_nonneg.mpr hκ) hR]
    · have hblo : (1/16:ℝ) ≤ b := le_of_not_gt hb
      have hh := mul_le_mul_of_nonneg_left hκg (show 0 ≤ 16*b by positivity)
      have hh' := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 16*κ by positivity)
      have h16 : 1 ≤ 16*κ*R := by nlinarith
      have hc16 : 16*κ ≤ subexpCoefficient U := by
        dsimp [subexpCoefficient,κ]
        have hcin := hU
        nlinarith
      exact (rectangleDistance_le_one μ (normalizedObservationSum X) A).trans
        (h16.trans (mul_le_mul_of_nonneg_right hc16 hR))
  exact (le_min (rectangleDistance_le_one μ (normalizedObservationSum X) A) hraw).trans
    (min_one_le_mul_min_one hC le_rfl)


/-- The ψ₁ transfer uses only the new bounded rate. -/
theorem corollary_two_of_sharp {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{u} U)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (X : Fin n → Ω → Vector p) {K : ℝ}
    (h : Psi1IndependentHypotheses μ X K)
    (haverage : ∀ j, (1/(n:ℝ))*∑ i, ∫ ω, X i ω j ^ 2 ∂μ = 1)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (normalizedObservationSum X)) :
    rectangleDistance μ (normalizedObservationSum X) A ≤ subexpCoefficient U *
      min 1 (subexpRate n p K (gaussianMaximumMean A)) := by
  exact subexp_of_sharp hU sharp μ hp hn X (psi1_exponentialHypotheses_exact h)
    (normalizedObservationSum_unit_diagonal_of_average_secondMoments
      (psi1_exponentialHypotheses_exact h) haverage) A hA


end SharpV9
