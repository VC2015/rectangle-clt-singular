import SharpV9.Bridge
import SharpV9.Rate
import RectangleCLTArxivV1.NormalizedObservationsIntrinsic

/-! V9 Theorem 1 and Corollary 1, conditional on the new Proposition H.1.
All supplier hypotheses from v1 are discharged on the actual independent array. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

/-- Proposition H.1 specialized to the all-face smoother. Uniform constants precede
all dimensions, laws and thresholds. This is an explicit premise, not an axiom. -/
def EntropyIncrement (B c D : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
    (∀ j, covariance μ (sumVector ξ) j j = 1) →
    ∀ A : Matrix (Fin p) (Fin p) ℝ, A * A.transpose = covariance μ (sumVector ξ) →
    ∀ s : FaceSmoother p, s.faces = Finset.univ →
    B*δ ≤ s.bandwidth → s.bandwidth*dimensionLog p ≤ c →
    OuterIncrements (normalizedSeededExpectation s μ ξ A (dimensionLog p*s.bandwidth^2))
      s.bandwidth ((2*(p:ℝ))^3) (D*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p)

def bandwidthFactor (B : ℝ) := max B (max relativeDerivativeBandwidth 16)
def pathCost (D : ℝ) :=
  2*directInitializationConstant+2*D+8*capSeededComparisonConstant intrinsicBoundaryConstant

theorem boundary_of_outer {B c D : ℝ} (ent : EntropyIncrement.{u} B c D)
    {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (small : bandwidthFactor B * δ * dimensionLog p ≤ c) :
    rectangleDistance μ (sumVector ξ) A ≤
      (pathCost D+9*intrinsicBoundaryConstant)*(bandwidthFactor B*δ)*
        intrinsicBoundaryCoefficient μ ξ A*dimensionLog p := by
  letI : NeZero p := ⟨by omega⟩
  let L := dimensionLog p
  let κ := intrinsicBoundaryCoefficient μ ξ A
  let b := bandwidthFactor B*δ
  have hL : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hδ := h.delta_pos hp hu
  have hκ : 1 ≤ κ := one_le_intrinsicBoundaryCoefficient μ ξ A hp
  have hc := intrinsicBoundaryConstant_pos
  have hband : relativeDerivativeBandwidth*δ ≤ b := mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hδ.le
  have h16 : 16*δ ≤ b := mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hδ.le
  have hδb : δ ≤ b := by linarith
  have hbpos := hδ.trans_le hδb
  have hsmooth : smoothingDiscrepancy μ (sumVector ξ) A b hbpos ≤ pathCost D*b*κ*L := by
    apply (smoothingDiscrepancy_le_iff μ (sumVector ξ) h.measurable_sum A b hbpos _).mpr
    intro lo hi
    let s := FaceSmoother.closedBox lo hi b hbpos
    have hb := relative_derivative_bandwidth_conditions hδ.le hband
    have hi0 := direct_initialization_intrinsic_of_envelope μ ξ h (relativeMomentBounds_of_envelope h)
      hu A hA s rfl hb.1 (zero_le_one.trans hκ)
      (fun v hv0 hv1 => integral_smallerEnvelope_directSlepian_intrinsic μ ξ h hu A hA s rfl hb.1 hv0 hv1)
    have hε : 0 ≤ L*b^2 := mul_nonneg (zero_le_one.trans hL) (sq_nonneg b)
    have ho := ent μ ξ h hp hu A hA s rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le) small
    have hs := seeded_of_outer μ ξ h hδ hp hu A hA s hb.2 h16 hc hκ
      (fun t ht => intrinsicRectangleConcentration_seededSplitBase h hp hu A hA 0 hε ht.1.le ht.2.le)
      hδb ho
    have ht := smoother_gap_le_actual_two_stage_gaps s μ ξ h.measurable A hε
    exact smooth_cost directInitializationConstant_pos.le (capSeededComparisonConstant_pos hc).le
      hδ (zero_le_one.trans hκ) (zero_le_one.trans hL) hδb
      (ht.trans (add_le_add hi0 hs))
  have hrho := (rectangleDistance_le_smoothingDiscrepancy_intrinsic hp μ (sumVector ξ)
    h.measurable_sum A hc.le hδ.le (zero_le_one.trans hκ) hbpos hδb
    (intrinsicRectangleConcentration_bounded_endpoint h hp hu A)
    (intrinsicRectangleConcentration_gaussian_endpoint μ ξ hp A (fun j => by rw [hA,hu j]))).trans
      (add_le_add_right hsmooth _)
  apply hrho.trans
  change pathCost D*b*κ*L+9*intrinsicBoundaryConstant*b*κ*L ≤
    (pathCost D+9*intrinsicBoundaryConstant)*b*κ*L
  exact le_of_eq (by ring)

def sharpConstant (B c D : ℝ) := rateConst (bandwidthFactor B) c
  (pathCost D + 9*intrinsicBoundaryConstant) intrinsicGaussianCoefficientConstant
    (Real.sqrt (2/Real.pi))

/-- No residual log, rank, independence of coordinates or covariance gap.
Only V9 H.1 remains as a proof premise beyond the array hypotheses. -/
theorem theorem_one_of_H1 {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (ent : EntropyIncrement.{u} B c D)
    {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ} (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ)) :
    rectangleDistance μ (sumVector ξ) A ≤
      sharpConstant B c D * min 1 (δ*gaussianMaximumMean A*dimensionLog p) := by
  have hb : 1 ≤ bandwidthFactor B :=
    relativeDerivativeBandwidth_ge_one.trans ((le_max_left _ _).trans (le_max_right _ _))
  have ht : 0 ≤ pathCost D + 9*intrinsicBoundaryConstant := by
    have hi := directInitializationConstant_pos
    have h0 := intrinsicBoundaryConstant_pos
    have he := capSeededComparisonConstant_pos h0
    unfold pathCost
    positivity
  have hd (j : Fin p) : (A*A.transpose) j j = 1 := by rw [hA,hu j]
  exact upgrade (h.delta_pos hp hu) (log_exp_mul_nat_ge_one hp) hb hc ht
    (by positivity : 0 < Real.sqrt (2/Real.pi)) (sqrt_two_div_pi_le_gaussianMaximumMean hp A hd)
    (rectangleDistance_le_one μ (sumVector ξ) A)
    (intrinsicBoundaryCoefficient_le_gaussian h hp hu A hA)
    (boundary_of_outer ent μ ξ h hp hu A hA)

/-- The normalized version follows with the same constant. -/
theorem corollary_one_of_H1 {B c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (ent : EntropyIncrement.{u} B c D)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p n : ℕ} {X : Fin n → Ω → Vector p} {M : ℝ}
    (h : BoundedIndependentHypotheses μ X M) (hp : 1 ≤ p) (_hn : 1 ≤ n)
    (ha : ∀ j, (1 / (n : ℝ)) * (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) = 1)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = covariance μ (normalizedObservationSum X)) :
    rectangleDistance μ (normalizedObservationSum X) A ≤ sharpConstant B c D *
      min 1 (M * gaussianMaximumMean A * dimensionLog p / Real.sqrt (n:ℝ)) := by
  have hξ := boundedIndependent_normalizedObservationArray h
  have hu := covariance_normalizedObservationArray_diagonal h ha
  have hf : A * A.transpose = covariance μ (sumVector (normalizedObservationArray X)) := by
    simpa only [sum_normalizedObservationArray] using hA
  have hr := theorem_one_of_H1 hc hD ent μ (normalizedObservationArray X) hξ hp hu A hf
  rw [sum_normalizedObservationArray, div_mul_eq_mul_div, div_mul_eq_mul_div] at hr
  exact hr
end SharpV9
