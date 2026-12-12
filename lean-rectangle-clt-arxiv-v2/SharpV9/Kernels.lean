import SharpV9.Standardize
import SharpV9.Cutoff

/-! V9, Appendix E. Adapted from the corresponding v1 conditional truncation
proofs with the sharper bounded estimate on the retained product law. -/
noncomputable section
namespace SharpV9.Poly
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

theorem retained {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) {p n : ℕ}
    (μ : Fin n → Measure (Vector p)) [∀ i, IsProbabilityMeasure (μ i)]
    {B T q : ℝ} (h : ∀ i, ConditionalTruncationMomentHypotheses (μ i) B T q)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (_hB : 1 ≤ B) (mask : Fin n → Bool)
    (A C : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = originalAverageCovariance μ)
    (hunit : ∀ j, (A * A.transpose) j j = 1)
    (hgood : matrixMaxEntryNorm (conditionalCovarianceForMask μ T mask - A * A.transpose) ≤ 1 / 2)
    (hC : C * C.transpose = conditionalCovarianceForMask μ T mask) :
    rectangleDistance (conditionalGoodProductLaw μ T)
      (normalizedObservationSum (conditionalRetainedSummand μ T mask)) C ≤
      U * min 1
        ((8 * Real.sqrt (4 / 3 : ℝ)) *
          (gaussianMaximumMean A * (T / Real.sqrt (n : ℝ)) * dimensionLog p)) := by
  let i : Fin n := ⟨0, by omega⟩
  have hT : 0 ≤ T := (h i).threshold_pos.le
  have hc : covariance (conditionalGoodProductLaw μ T)
      (sumVector (normalizedSummands (conditionalRetainedSummand μ T mask))) =
        conditionalCovarianceForMask μ T mask := by
    rw [sumVector_normalizedSummands]
    ext j k
    exact conditionalRetained_normalized_covariance μ hT mask j k
  have hl := conditionalRetained_marginal_lower_bound μ hT mask (A * A.transpose) hunit hgood
  rw [← sumVector_normalizedSummands] at hl
  have hb := marginal hU sharp (conditionalGoodProductLaw μ T)
    (normalizedSummands (conditionalRetainedSummand μ T mask))
    (conditionalRetained_normalized_boundedIndependent μ hT mask) hp hl C (hC.trans hc.symm)
  rw [sumVector_normalizedSummands] at hb
  have hg := conditionalCovarianceForMask_gaussianMaximumMean_le μ h mask A C hA hC
  have hL : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hrate : 4 * ((2 * T / Real.sqrt (n : ℝ)) * gaussianMaximumMean C * dimensionLog p) ≤
      (8 * Real.sqrt (4 / 3 : ℝ)) *
        (gaussianMaximumMean A * (T / Real.sqrt (n : ℝ)) * dimensionLog p) := by
    have hh := mul_le_mul_of_nonneg_left hg
      (show 0 ≤ (T / Real.sqrt (n : ℝ)) * dimensionLog p by positivity)
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8) using 1 <;> ring
  exact hb.trans (mul_le_mul_of_nonneg_left (min_le_min_left 1 hrate) hU.le)

noncomputable def retainedCost (U : ℝ) (n p : ℕ) (T g : ℝ) : ℝ :=
  U * (8 * Real.sqrt (4 / 3 : ℝ)) *
    (g * (T / Real.sqrt (n : ℝ)) * dimensionLog p)

noncomputable def kernelCost (U : ℝ) (n p : ℕ) (T g v a r : ℝ) : ℝ :=
  retainedCost U n p T g + 8 * g * r +
    16 * g * Real.sqrt (a * dimensionLog p) + 20 * g * Real.sqrt (2 * v * dimensionLog p)

theorem good_kernel {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) {p n : ℕ}
    (μ : Fin n → Measure (Vector p)) [∀ i, IsProbabilityMeasure (μ i)]
    {B T q : ℝ} (h : ∀ i, ConditionalTruncationMomentHypotheses (μ i) B T q)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hB : 1 ≤ B) (tag : TruncationTag p n)
    (A C₀ : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = originalAverageCovariance μ)
    (hunit : ∀ j, (A * A.transpose) j j = 1)
    (hC₀ : C₀ * C₀.transpose = conditionalAllCovariance μ T)
    (hv : truncationVarianceBudget B T q ≤ 1 / 4)
    (hgood : matrixMaxEntryNorm (conditionalCovarianceForMask μ T tag.1 - A * A.transpose) ≤ 1 / 2)
    (R : Rect p) :
    rectangleError (conditionalTruncationKernel μ T tag)
      (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A R ≤
      retainedCost U n p T (gaussianMaximumMean A) +
        8 * gaussianMaximumMean A * ‖conditionalNormalizedShift μ T tag‖ +
        16 * gaussianMaximumMean A * Real.sqrt
          (matrixMaxDiagonal (conditionalAllCovariance μ T -
            conditionalCovarianceForMask μ T tag.1) * dimensionLog p) +
        20 * gaussianMaximumMean A * Real.sqrt (2 * truncationVarianceBudget B T q * dimensionLog p) := by
  let i : Fin n := ⟨0, by omega⟩
  have hT : 0 ≤ T := (h i).threshold_pos.le
  obtain ⟨C, hC⟩ := conditionalRetained_gaussian_factor_exists μ hT tag.1
  let r := conditionalNormalizedShift μ T tag
  let W := normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)
  have hbounded : |(conditionalTruncationKernel μ T tag).real (W ⁻¹' R.carrier) -
      (gaussianLaw C).real ((fun x => x + r) ⁻¹' R.carrier)| ≤
      retainedCost U n p T (gaussianMaximumMean A) := by
    rw [conditionalKernel_rectangle_error_eq]
    have hh := (rectangleError_le_rectangleDistance (conditionalGoodProductLaw μ T)
      (normalizedObservationSum (conditionalRetainedSummand μ T tag.1)) C (R.pullbackAdd r)).trans
      (retained hU sharp μ h hp hn hB tag.1 A C hA hunit hgood hC)
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hU.le).trans_eq
    unfold retainedCost
    ring
  have hCdiag (j : Fin p) : (1 / 2 : ℝ) ≤ (C * C.transpose) j j := by
    have he := ((norm_le_pi_norm
      (fun k => (conditionalCovarianceForMask μ T tag.1 - A * A.transpose) j k) j).trans
      (norm_le_pi_norm (fun j k => (conditionalCovarianceForMask μ T tag.1 - A * A.transpose) j k) j)).trans hgood
    simp only [Matrix.sub_apply, Real.norm_eq_abs, hunit j] at he
    rw [hC]
    linarith [(abs_le.mp he).1]
  have hCwidth : gaussianMaximumMean C ≤ 2 * gaussianMaximumMean A := by
    have hh := conditionalCovarianceForMask_gaussianMaximumMean_le μ h tag.1 A C hA hC
    have hs : Real.sqrt (4 / 3 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3), Real.sqrt_nonneg (4 / 3 : ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_right hs (gaussianMaximumMean_nonneg A))
  have hshift : |(gaussianLaw C).real ((fun x => x + r) ⁻¹' R.carrier) -
      (gaussianLaw C).real R.carrier| ≤ 8 * gaussianMaximumMean A * ‖r‖ := by
    have hh := gaussian_rectangle_shift_min_variance hp C
      (by norm_num : (0 : ℝ) < 1 / 2) hCdiag r R
    norm_num at hh
    apply hh.trans
    have hmul := mul_le_mul_of_nonneg_right hCwidth (norm_nonneg r)
    nlinarith only [hmul]
  have hmask := conditionalMaskGaussian_rectangleDistance_diagonal μ h hp hn tag.1 A C C₀ hA hunit hC hC₀ hgood
  have hdet := conditionalAllGaussian_rectangleDistance_intrinsic μ h hp hn A C₀ hA hunit hC₀ hv
  have hgauss := (rectangleError_le_rectangleDistance (gaussianLaw C) id A R).trans
    ((rectangleDistance_gaussian_triangle (gaussianLaw C) id C₀ A).trans (add_le_add hmask hdet))
  unfold rectangleError at hgauss ⊢
  simp only [Set.preimage_id] at hgauss
  have ht₁ := abs_sub_le ((conditionalTruncationKernel μ T tag).real (W ⁻¹' R.carrier))
    ((gaussianLaw C).real ((fun x => x + r) ⁻¹' R.carrier)) ((gaussianLaw A).real R.carrier)
  have ht₂ := abs_sub_le ((gaussianLaw C).real ((fun x => x + r) ⁻¹' R.carrier))
    ((gaussianLaw C).real R.carrier) ((gaussianLaw A).real R.carrier)
  change |(conditionalTruncationKernel μ T tag).real (W ⁻¹' R.carrier) - (gaussianLaw A).real R.carrier| ≤ _
  dsimp only [r] at hshift
  linarith only [ht₁, ht₂, hbounded, hshift, hgauss]


theorem kernel_bound {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) {p n : ℕ}
    (μ : Fin n → Measure (Vector p)) [∀ i, IsProbabilityMeasure (μ i)]
    {B T q : ℝ} (h : ∀ i, ConditionalTruncationMomentHypotheses (μ i) B T q)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hB : 1 ≤ B) (tag : TruncationTag p n)
    (A C₀ : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = originalAverageCovariance μ)
    (hunit : ∀ j, (A * A.transpose) j j = 1)
    (hC₀ : C₀ * C₀.transpose = conditionalAllCovariance μ T)
    (hv : truncationVarianceBudget B T q ≤ 1 / 4) (R : Rect p) :
    rectangleError (conditionalTruncationKernel μ T tag)
      (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A R ≤
      kernelCost U n p T (gaussianMaximumMean A) (truncationVarianceBudget B T q)
        (matrixMaxDiagonal (conditionalAllCovariance μ T - conditionalCovarianceForMask μ T tag.1))
        ‖conditionalNormalizedShift μ T tag‖ +
      2 * matrixMaxEntryNorm (conditionalCovarianceForMask μ T tag.1 - A * A.transpose) := by
  by_cases hgood : matrixMaxEntryNorm (conditionalCovarianceForMask μ T tag.1 - A * A.transpose) ≤ 1 / 2
  · exact (good_kernel hU sharp μ h hp hn hB tag A C₀ hA hunit hC₀ hv hgood R).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _)))
  · have hbad : (1 : ℝ) ≤ 2 * matrixMaxEntryNorm
        (conditionalCovarianceForMask μ T tag.1 - A * A.transpose) := by linarith
    have hcost : 0 ≤ kernelCost U n p T (gaussianMaximumMean A)
        (truncationVarianceBudget B T q)
        (matrixMaxDiagonal (conditionalAllCovariance μ T - conditionalCovarianceForMask μ T tag.1))
        ‖conditionalNormalizedShift μ T tag‖ := by
      let i : Fin n := ⟨0, by omega⟩
      have hT := (h i).threshold_pos.le
      have hg := gaussianMaximumMean_nonneg A
      have hconst := hU.le
      have hL : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
      unfold kernelCost retainedCost
      positivity
    exact (rectangleError_le_one _ _ _ R).trans
      (hbad.trans (le_add_of_nonneg_left hcost))

theorem averaged {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) {p n : ℕ}
    (μ : Fin n → Measure (Vector p)) [∀ i, IsProbabilityMeasure (μ i)]
    {B T q : ℝ} (h : ∀ i, ConditionalTruncationMomentHypotheses (μ i) B T q)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = originalAverageCovariance μ)
    (hunit : ∀ j, (A * A.transpose) j j = 1)
    (hv : truncationVarianceBudget B T q ≤ 1 / 4) :
    rectangleDistance (Measure.pi μ)
      (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A ≤
      retainedCost U n p T (gaussianMaximumMean A) +
        8 * gaussianMaximumMean A *
          (∫ x, ‖conditionalNormalizedShift μ T
            (observedTruncationMask T x, observedExceptionalArray T x)‖ ∂Measure.pi μ) +
        16 * gaussianMaximumMean A * Real.sqrt (dimensionLog p) *
          Real.sqrt (10 * truncationVarianceBudget B T q) +
        20 * gaussianMaximumMean A * Real.sqrt (2 * truncationVarianceBudget B T q * dimensionLog p) +
        12 * truncationVarianceBudget B T q := by
  let i : Fin n := ⟨0, by omega⟩
  let v := truncationVarianceBudget B T q
  let g := gaussianMaximumMean A
  let L := dimensionLog p
  let b := retainedCost U n p T g
  let s := 20 * g * Real.sqrt (2 * v * L)
  let d : (Fin n → Vector p) → ℝ := fun x => matrixMaxEntryNorm
    (conditionalCovarianceForMask μ T (observedTruncationMask T x) - A * A.transpose)
  let r : (Fin n → Vector p) → ℝ := fun x => ‖conditionalNormalizedShift μ T
    (observedTruncationMask T x, observedExceptionalArray T x)‖
  let f : (Fin n → Vector p) → ℝ := fun x => matrixMaxDiagonal
    (conditionalAllCovariance μ T - conditionalCovarianceForMask μ T (observedTruncationMask T x))
  let S : (Fin n → Vector p) → ℝ := fun x => Real.sqrt (f x)
  let F : (Fin n → Vector p) → ℝ := fun x => b + 8 * g * r x +
    (16 * g * Real.sqrt L) * S x + s + 2 * d x
  have hv0 : 0 ≤ v := (h i).varianceBudget_nonneg
  have hg : 0 ≤ g := gaussianMaximumMean_nonneg A
  have hL : 0 ≤ L := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  have hd0 (x : Fin n → Vector p) : 0 ≤ d x := norm_nonneg _
  have hf0 (x : Fin n → Vector p) : 0 ≤ f x := matrixMaxDiagonal_nonneg _
  have hiD : Integrable d (Measure.pi μ) := integrable_observedConditionalCovarianceDeviation μ T (A * A.transpose)
  have hiR : Integrable r (Measure.pi μ) := by
    simpa only [conditionalNormalizedShift] using observed_exceptional_shift_norm_integrable μ h
  have hiF0 : Integrable f (Measure.pi μ) := integrable_observedOmittedDiagonalMaximum μ T
  have hiS : Integrable S (Measure.pi μ) := integrable_sqrt_of_integrable_nonneg (Measure.pi μ) f hiF0 hf0
  have hi₁ := (integrable_const b).add (hiR.const_mul (8 * g))
  have hi₂ := hi₁.add (hiS.const_mul (16 * g * Real.sqrt L))
  have hi₃ := hi₂.add (integrable_const s)
  have hiF : Integrable F (Measure.pi μ) := hi₃.add (hiD.const_mul 2)
  have hEd : (∫ x, d x ∂Measure.pi μ) ≤ 6 * v := by
    dsimp only [d, v]
    rw [hA]
    exact Printed.expected_conditional_covariance_deviation_le μ h hn
  have hES : (∫ x, S x ∂Measure.pi μ) ≤ Real.sqrt (10 * v) := by
    apply (integral_sqrt_le_sqrt_integral (Measure.pi μ) f hiF0 hf0).trans
    apply Real.sqrt_le_sqrt
    have hh := expected_observedOmittedDiagonalMaximum_le μ h hn
    change (∫ x, f x ∂Measure.pi μ) ≤ 2 * v at hh
    exact hh.trans (by linarith)
  have hEF : (∫ x, F x ∂Measure.pi μ) = b + 8 * g * (∫ x, r x ∂Measure.pi μ) +
      (16 * g * Real.sqrt L) * (∫ x, S x ∂Measure.pi μ) + s + 2 * (∫ x, d x ∂Measure.pi μ) := by
    change (∫ x, ((b + 8 * g * r x) + (16 * g * Real.sqrt L) * S x + s) + 2 * d x ∂Measure.pi μ) = _
    have he₄ := integral_add hi₃ (hiD.const_mul 2)
    have he₃ := integral_add hi₂ (integrable_const s)
    have he₂ := integral_add hi₁ (hiS.const_mul (16 * g * Real.sqrt L))
    have he₁ := integral_add (integrable_const b) (hiR.const_mul (8 * g))
    simp only [Pi.add_apply] at he₄ he₃ he₂ he₁
    rw [he₄, he₃, he₂, he₁]
    simp only [integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]
  obtain ⟨C₀, hC₀⟩ := conditionalRetained_gaussian_factor_exists μ (h i).threshold_pos.le (fun _ => false)
  apply rectangleDistance_le
  intro R
  have hpoint (x : Fin n → Vector p) :
      rectangleError (conditionalTruncationKernel μ T
        (observedTruncationMask T x, observedExceptionalArray T x))
        (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A R ≤ F x := by
    have hh := kernel_bound hU sharp μ h hp hn hB
      (observedTruncationMask T x, observedExceptionalArray T x) A C₀ hA hunit hC₀ hv R
    convert hh using 1
    dsimp [kernelCost, F, f, S, b, g, r, d, s, L]
    rw [Real.sqrt_mul (hf0 x)]
    ring
  have havg := (rectangleError_le_integral_conditionalKernel_rectangleError μ T A R).trans
    (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) hiF (ae_of_all _ hpoint))
  rw [hEF] at havg
  have hES' := mul_le_mul_of_nonneg_left hES
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hg) (Real.sqrt_nonneg L))
  have hEd' := mul_le_mul_of_nonneg_left hEd (by norm_num : (0 : ℝ) ≤ 2)
  change _ ≤ b + 8 * g * (∫ x, r x ∂Measure.pi μ) +
    16 * g * Real.sqrt L * Real.sqrt (10 * v) + s + 12 * v
  linarith only [havg, hES', hEd']

end SharpV9.Poly
