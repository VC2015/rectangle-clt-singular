import SharpV9.Printed

/-! Keep the two branches in Lemma G.2 before the geometric mean step in the public complementary estimate. The bound is uniform in the three copy switches and the segment parameter. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

theorem cap_pair_minimum {Ω : Type*} [MeasurableSpace Ω] {p r n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ) (A : Matrix (Fin p) (Fin r) ℝ)
    (hA : A*A.transpose = covariance μ (sumVector ξ))
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (s : FaceSmoother p) (hband : 16*δ ≤ s.bandwidth) (x : Vector p) (f g : Face p)
    (hr : (faceDot (capRectangularFactorNormal A f) (capRectangularFactorNormal A g))^2 < 1)
    {ε t θ : ℝ} (he : 0 ≤ ε) (ht : t ∈ Ioo (0:ℝ) 1) (hs : θ ∈ Icc (0:ℝ) 1)
    (Y W S : Bool) :
    let ν := Real.sqrt (1 - (faceDot (capRectangularFactorNormal A f)
      (capRectangularFactorNormal A g))^2)
    |capSeededPairContribution s μ ξ A x ε t θ f g Y W S| ≤
      2*capComplementaryConstant * min (δ^2 * ν / s.bandwidth^2)
        ((r:ℝ)*δ^2/(ν*(t+ε))) := by
  intro ν
  have hp := add_pos_of_pos_of_nonneg ht.1 he
  have hd : ∀ j, (A*A.transpose) j j = 1 := by rw [hA]; exact hu
  have hfg : f ≠ g := by
    intro eq
    subst g
    have e : faceDot (capRectangularFactorNormal A f) (capRectangularFactorNormal A f) = 1 := by
      simpa only [faceDot,vectorNormSq,pow_two] using capRectangularFactorNormal_unit A hd f
    rw [e] at hr
    norm_num at hr
  have hv : 0 < ν := Real.sqrt_pos.mpr (sub_pos.mpr hr)
  have hc := capComplementaryConstant_nonneg
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [cap_seeded_pair_contribution_eq_second h A hA hu s x f g hfg he
      (Ioo_subset_Icc_self ht) hp Y W S]
    apply (cap_seeded_small_angle_pattern_bound h A hA hu s hband x f g hr he
      (Ioo_subset_Icc_self ht) hs Y W S).trans
    calc
      _ = capSmallPairComplementaryConstant * (δ^2 * ν / s.bandwidth^2) := by unfold ν capSmallPairComplementaryConstant; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [capComplementaryConstant_ge_smallPair])
        (by positivity)
  · have hb : |capSeededPairContribution s μ ξ A x ε t θ f g Y W S| ≤
        capLargePairComplementaryConstant * δ^2 * (r:ℝ) /
          (ν * (seededSplitGaussianScale ε t)^2) :=
      cap_seeded_pair_pattern_bound h A hA hu s hband x f g hr he
        (Ioo_subset_Icc_self ht) hs hp Y W S
    refine hb.trans ?_
    rw [seededSplitGaussianScale,Real.sq_sqrt (by positivity)]
    calc
      _ = 2 * capLargePairComplementaryConstant * ((r:ℝ)*δ^2/(ν*(t+ε))) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [capComplementaryConstant_ge_largePair])
        (by positivity)

end SharpV9
