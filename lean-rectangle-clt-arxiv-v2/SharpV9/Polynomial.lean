import SharpV9.Kernels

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

noncomputable def transferConstant (U : ℝ) : ℝ :=
  1 + U * (8 * Real.sqrt (4 / 3 : ℝ)) +
    16 * envelopeMaximumConstant + 16 * Real.sqrt 10 + 20 * Real.sqrt 2 +
    24 / Real.sqrt (2 / Real.pi)

theorem one_le_transferConstant {U : ℝ} (hU : 0 < U) : 1 ≤ transferConstant U := by
  have hu := hU.le
  have he := zero_le_one.trans one_le_envelopeMaximumConstant
  unfold transferConstant
  have hpos : 0 ≤ U * (8 * Real.sqrt (4 / 3 : ℝ)) +
      16 * envelopeMaximumConstant + 16 * Real.sqrt 10 + 20 * Real.sqrt 2 +
      24 / Real.sqrt (2 / Real.pi) := by positivity
  linarith

private theorem weighted_threshold_sum_le {a b c t z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    a * t + b * (z + w) + c * z ≤ (1 + a + b + c) * (t + z + w) := by
  nlinarith only [mul_nonneg ha (add_nonneg hz hw), mul_nonneg hb ht,
    mul_nonneg hc (add_nonneg ht hw), add_nonneg (add_nonneg ht hz) hw]

/-- The optimized quantity retains exactly `gΣ/√L` relative to the archived
cutoff algebra; every probabilistic estimate is proved in the new modules. -/
theorem threshold_bound {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) {p n : ℕ}
    (μ : Fin n → Measure (Vector p)) [∀ i, IsProbabilityMeasure (μ i)]
    {B T q : ℝ} (h : ∀ i, ConditionalTruncationMomentHypotheses (μ i) B T q)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = originalAverageCovariance μ)
    (hunit : ∀ j, (A * A.transpose) j j = 1) :
    rectangleDistance (Measure.pi μ)
      (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A ≤
      transferConstant U * min 1
        ((gaussianMaximumMean A / Real.sqrt (dimensionLog p)) *
          thresholdRate n p B T q) := by
  let i : Fin n := ⟨0, by omega⟩
  let g := gaussianMaximumMean A
  let L := dimensionLog p
  let v := truncationVarianceBudget B T q
  let k := Real.sqrt (2 / Real.pi)
  let a := U * (8 * Real.sqrt (4 / 3 : ℝ))
  let b := 16 * envelopeMaximumConstant
  let c := 16 * Real.sqrt 10 + 20 * Real.sqrt 2 + 24 / k
  let s := Real.sqrt L
  let t := (g / s) * (T / Real.sqrt (n : ℝ) * L ^ (3 / 2 : ℝ))
  let z := (g / s) * (L * Real.sqrt v)
  let w := (g / s) * polynomialEnvelopeV n p B q
  have hk : 0 < k := by dsimp [k]; positivity
  have hg : 0 ≤ g := gaussianMaximumMean_nonneg A
  have hglow : k ≤ g := sqrt_two_div_pi_le_gaussianMaximumMean hp A hunit
  have hL1 : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hs : 0 < s := Real.sqrt_pos.mpr hL
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hL1
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL.le
  have hv0 : 0 ≤ v := (h i).varianceBudget_nonneg
  have hT : 0 ≤ T := (h i).threshold_pos.le
  have hc0 : 0 ≤ g / s := div_nonneg hg hs.le
  have ha : 0 ≤ a := by dsimp [a]; exact mul_nonneg hU.le (by positivity)
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (zero_le_one.trans one_le_envelopeMaximumConstant)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hw : 0 ≤ w := by dsimp [w, polynomialEnvelopeV]; positivity
  have hsum : (g / s) * thresholdRate n p B T q = t + z + w := by
    dsimp [thresholdRate, t, z, w, L, v]
    ring
  have hzEq : z = g * s * Real.sqrt v := by
    dsimp [z]
    calc
      _ = (g * (L * Real.sqrt v)) / s := by ring
      _ = _ := by
        apply (div_eq_iff hs.ne').mpr
        nlinarith only [congrArg (fun x => g * Real.sqrt v * x) hs2]
  have hzlow : k * Real.sqrt v ≤ z := by
    rw [hzEq]
    have h₁ := mul_le_mul_of_nonneg_right hglow (Real.sqrt_nonneg v)
    have h₂ := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hg (Real.sqrt_nonneg v))
    nlinarith only [h₁, h₂]
  have hcoef : 24 / k ≤ transferConstant U := by
    change 24 / k ≤ 1 + a + b + 16 * Real.sqrt 10 + 20 * Real.sqrt 2 + 24 / k
    have hpos : 0 ≤ 1 + a + b + 16 * Real.sqrt 10 + 20 * Real.sqrt 2 := by positivity
    linarith
  have hraw : rectangleDistance (Measure.pi μ)
      (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A ≤
        transferConstant U * (t + z + w) := by
    by_cases hv : v ≤ 1 / 4
    · have hcut := averaged hU sharp μ h hp hn hB A hA hunit hv
      have hshift := Printed.observed_exceptional_shift_maximum_le μ h hp hn
      change s * (∫ x, ‖conditionalNormalizedShift μ T
        (observedTruncationMask T x, observedExceptionalArray T x)‖ ∂Measure.pi μ) ≤
        (2 * envelopeMaximumConstant) * (L * Real.sqrt v + polynomialEnvelopeV n p B q) at hshift
      have hshift' : 8 * g * (∫ x, ‖conditionalNormalizedShift μ T
          (observedTruncationMask T x, observedExceptionalArray T x)‖ ∂Measure.pi μ) ≤ b * (z + w) := by
        have hh := mul_le_mul_of_nonneg_left hshift (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hc0)
        convert hh using 1 <;> dsimp [b, z, w] <;> field_simp [hs.ne'] <;> ring
      have hbounded : retainedCost U n p T g = a * t := by
        dsimp [retainedCost, a, t]
        rw [rpow_three_halves_eq_mul_sqrt hL]
        change _ = U * (8 * Real.sqrt (4 / 3 : ℝ)) *
          ((g / s) * (T / Real.sqrt (n : ℝ) * (L * s)))
        dsimp only [L, s]
        field_simp [hs.ne']
        ring
      have hgauss₁ : 16 * g * s * Real.sqrt (10 * v) = (16 * Real.sqrt 10) * z := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10), hzEq]
        ring
      have hgauss₂ : 20 * g * Real.sqrt (2 * v * L) = (20 * Real.sqrt 2) * z := by
        rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv0),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hzEq]
        dsimp only [s]
        ring
      have hvs : v ≤ Real.sqrt v := by
        nlinarith [Real.sq_sqrt hv0, Real.sqrt_nonneg v]
      have hvariance : 12 * v ≤ (24 / k) * z := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hk).mpr
        have hh := mul_le_mul_of_nonneg_left hvs (show 0 ≤ 12 * k by positivity)
        nlinarith only [hh, hzlow, hz]
      rw [hbounded, hgauss₁, hgauss₂] at hcut
      have hwgt := weighted_threshold_sum_le ha hb hc ht hz hw
      change rectangleDistance (Measure.pi μ)
        (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A ≤
          a * t + 8 * g * (∫ x, ‖conditionalNormalizedShift μ T
            (observedTruncationMask T x, observedExceptionalArray T x)‖ ∂Measure.pi μ) +
          (16 * Real.sqrt 10) * z + (20 * Real.sqrt 2) * z + 12 * v at hcut
      calc
        _ ≤ a * t + b * (z + w) + c * z := by
          dsimp only [c]
          linarith only [hcut, hshift', hvariance]
        _ ≤ (1 + a + b + c) * (t + z + w) := hwgt
        _ = _ := by dsimp [transferConstant, a, b, c, k]; ring
    · have hsv : (1 / 2 : ℝ) ≤ Real.sqrt v := by
        nlinarith [Real.sq_sqrt hv0, Real.sqrt_nonneg v]
      have hlow : 1 ≤ (24 / k) * z := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hk).mpr
        have hh := mul_le_mul_of_nonneg_left hsv hk.le
        nlinarith only [hzlow, hh, hk.le]
      exact (rectangleDistance_le_one _ _ _).trans (hlow.trans
        (mul_le_mul hcoef (by linarith : z ≤ t + z + w) hz
          (zero_le_one.trans (one_le_transferConstant hU))))
  have hcap := intrinsic_capped_of_le_one_and_mul (add_nonneg (add_nonneg ht hz) hw)
    (rectangleDistance_le_one (Measure.pi μ)
      (normalizedObservationSum (fun i (x : Fin n → Vector p) => x i)) A) hraw
  rw [max_eq_right (one_le_transferConstant hU)] at hcap
  change _ ≤ transferConstant U * min 1
    ((g / s) * thresholdRate n p B T q)
  rw [hsum]
  exact hcap

noncomputable def envelopeConstant (U : ℝ) : ℝ :=
  4 * transferConstant U * max 1 (1 / Real.sqrt (2 / Real.pi))

theorem envelopeConstant_pos {U : ℝ} (hU : 0 < U) : 0 < envelopeConstant U := by
  have hc := zero_lt_one.trans_le (one_le_transferConstant hU)
  have hm : (0 : ℝ) < max 1 (1 / Real.sqrt (2 / Real.pi)) := zero_lt_one.trans_le (le_max_left _ _)
  unfold envelopeConstant
  positivity

/-- The actual envelope-only CLT, with no coordinate fourth-moment
assumption, at the precise Gaussian width of the original covariance. -/
theorem polynomial_of_sharp {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {B q : ℝ} (hB : 1 ≤ B) (hq : 2 < q)
    (X : Fin n → Ω → Vector p) (h : PolynomialEnvelopeHypotheses μ X q B)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A * A.transpose = covariance μ (normalizedObservationSum X)) :
    rectangleDistance μ (normalizedObservationSum X) A ≤
      envelopeConstant U * min 1
        (widthRate n p B q (gaussianMaximumMean A)) := by
  let k := Real.sqrt (2 / Real.pi)
  let g := gaussianMaximumMean A
  let L := dimensionLog p
  let R := widthRate n p B q g
  let K := max 1 (1 / k)
  have hk : 0 < k := by dsimp [k]; positivity
  have hg : 0 ≤ g := gaussianMaximumMean_nonneg A
  have hL1 : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hR : 0 ≤ R := widthRate_nonneg hn hp (zero_le_one.trans hB) hg q
  have hK : 1 ≤ K := le_max_left _ _
  have hC : 1 ≤ transferConstant U := (one_le_transferConstant hU)
  have hunit (j : Fin p) : (A * A.transpose) j j = 1 := by rw [hA]; exact h.unit_covariance hq j
  have hglow : k ≤ g := sqrt_two_div_pi_le_gaussianMaximumMean hp A hunit
  by_cases hlarge : dimensionLog p ≤ (n : ℝ)
  · let T := threshold n p B q
    have hT : 2 * B ≤ T := threshold_ge hp hn (zero_le_one.trans hB)
      (by linarith : 0 < q) hlarge
    let ν : Fin n → Measure (Vector p) := fun i => μ.map (X i)
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    have hm := h.conditional_marginal_inputs hq hB hT
    have hAf : A * A.transpose = originalAverageCovariance ν :=
      hA.trans (h.covariance_eq_originalAverageCovariance hq hB hn)
    have hb := threshold_bound hU sharp ν hm hp hn hB A hAf hunit
    rw [normalized_product_rectangleDistance_eq μ X h.measurable h.independent] at hb
    have hr := mul_le_mul_of_nonneg_left (cutoff_threshold_rate_le hp hn
      (zero_lt_one.trans_le hB) hq) (div_nonneg hg hs.le)
    have hr' : (g / Real.sqrt L) * thresholdRate n p B T q ≤ 4 * R := by
      rw [show R = (g / Real.sqrt L) * polynomialEnvelopeV n p B q from
        widthRate_eq hp B q g]
      convert hr using 1; ring
    have hcap := min_one_le_mul_min_one (by norm_num : (1 : ℝ) ≤ 4) hr'
    have hfinal := hb.trans (mul_le_mul_of_nonneg_left hcap (zero_le_one.trans hC))
    have hscale : 4 * transferConstant U ≤ envelopeConstant U := by
      unfold envelopeConstant
      exact le_mul_of_one_le_right (by linarith : 0 ≤ 4 * transferConstant U) hK
    exact hfinal.trans (by
      convert mul_le_mul_of_nonneg_right hscale (le_min zero_le_one hR) using 1; ring)
  · have hsmall : (n : ℝ) ≤ dimensionLog p := le_of_not_ge hlarge
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hratio : 1 ≤ (dimensionLog p) / (n : ℝ) := (one_le_div hnR).mpr hsmall
    have ha : 0 ≤ (1 / 2 : ℝ) - 1 / q := by
      have hqp : 0 < q := by linarith
      have hrec : 1 / q ≤ (1 / 2 : ℝ) := (div_le_iff₀ hqp).mpr (by linarith)
      linarith
    have hpw := Real.one_le_rpow hratio ha
    have hOld : L ≤ polynomialEnvelopeV n p B q := by
      rw [ratio hp hn]
      have hbL : L ≤ B * L := le_mul_of_one_le_left hL.le hB
      exact hbL.trans (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hB) hL.le) hpw)
    have hlow : k ≤ R := by
      rw [show R = (g / Real.sqrt L) * polynomialEnvelopeV n p B q from
        widthRate_eq hp B q g]
      have hh := mul_le_mul_of_nonneg_left hOld (div_nonneg hg hs.le)
      have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1
      have hs2 : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL.le
      have heq : (g / Real.sqrt L) * L = g * Real.sqrt L := by
        calc
          _ = (g * L) / Real.sqrt L := by ring
          _ = _ := by
            apply (div_eq_iff hs.ne').mpr
            nlinarith only [congrArg (fun x => g * x) hs2]
      rw [heq] at hh
      exact hglow.trans ((le_mul_of_one_le_right hg hs1).trans hh)
    have hone : 1 ≤ K * min 1 R := by
      by_cases hRone : R ≤ 1
      · rw [min_eq_right hRone]
        have hh := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hk.le)
        have hh' : 1 ≤ (1 / k) * R := by simpa only [one_div, inv_mul_cancel₀ hk.ne'] using hh
        exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
      · rw [min_eq_left (le_of_not_ge hRone), mul_one]
        exact hK
    have hsC : K ≤ envelopeConstant U := by
      unfold envelopeConstant
      exact le_mul_of_one_le_left (zero_le_one.trans hK) (by linarith : 1 ≤ 4 * transferConstant U)
    exact (rectangleDistance_le_one _ _ _).trans (hone.trans
      (mul_le_mul_of_nonneg_right hsC (le_min zero_le_one hR)))

/-- Theorem 2(i), with its constant fixed before all dimensions, arrays
and probability models. -/
theorem part_i {U : ℝ} (hU : 0 < U) (sharp : SharpBound.{0} U) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ EnvelopeBound.{u} q C := by
  refine ⟨envelopeConstant U, (envelopeConstant_pos hU), ?_⟩
  intro p n hp hn B hB Ω mΩ μ hprob X hX A hA
  exact polynomial_of_sharp hU sharp μ hp hn hB hq X hX A hA

end SharpV9.Poly
