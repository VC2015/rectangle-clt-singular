import SharpV9.Transfers

/-! Expose the supremum and the sixth powers in the printed H.1, and certify existence of a Gaussian factor for each bounded array at the new rates. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

universe u

def atThreshold (a : Faces p) (h : ℝ) (hh : 0 < h) : FaceSmoother p :=
  ⟨Finset.univ,a,h,hh⟩

theorem outer_supremum :
    ∃ B c D : ℝ, 8 ≤ B ∧ 0 < c ∧ 0 < D ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
        (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
        {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
        (∀ j, covariance μ (sumVector ξ) j j = 1) →
        ∀ A : Matrix (Fin p) (Fin p) ℝ, A * A.transpose = covariance μ (sumVector ξ) →
        ∀ (h : ℝ) (hh : 0 < h), B*δ ≤ h → h*dimensionLog p ≤ c →
        ∀ b d : ℝ, 0 ≤ b → b ≤ d → d ≤ 1/2 →
        (d ≤ h^2*(2*(p:ℝ))^6 ∨ 1/(2*(p:ℝ))^6 ≤ b) →
        (⨆ a : Faces p, |normalizedSeededExpectation (atThreshold a h hh) μ ξ A (dimensionLog p*h^2) d -
          normalizedSeededExpectation (atThreshold a h hh) μ ξ A (dimensionLog p*h^2) b|) ≤
        D*h*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p := by
  obtain ⟨B,c,D,hB,hc,hD,ent⟩ := appendix_H1.{u}
  refine ⟨B,c,D+1,hB,hc,by positivity,?_⟩
  intro Ω _ p n μ _ ξ δ hξ hp hu A hA h hh hδ hs b d hb hbd hd hw
  have hw' : d ≤ (h * (2*(p:ℝ))^3)^2 ∨ (1 / (2*(p:ℝ))^3)^2 ≤ b := by
    simpa only [mul_pow,div_pow,one_pow,←pow_mul,show 3*2=6 from rfl] using hw
  apply ciSup_le
  intro a
  have e := ent μ ξ hξ hp hu A hA (atThreshold a h hh) rfl hδ hs b d hb hbd hd hw'
  have hκ : 0 ≤ intrinsicBoundaryCoefficient μ ξ A := by
    unfold intrinsicBoundaryCoefficient
    exact le_min (Real.sqrt_nonneg _) (add_nonneg zero_le_one
      (le_max_of_le_right (gaussianMaximumMean_nonneg A)))
  have hl := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le) hκ) hl)

theorem theorem_one_factor_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
      {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
      (∀ j, covariance μ (sumVector ξ) j j = 1) →
      ∃ A : Matrix (Fin p) (Fin p) ℝ, A * A.transpose = covariance μ (sumVector ξ) ∧
        rectangleDistance μ (sumVector ξ) A ≤
          C * min 1 (δ * gaussianMaximumMean A * dimensionLog p) ∧
        rectangleDistance μ (sumVector ξ) A ≤ C * min 1 (δ * dimensionLog p^(3/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := theorem_one.{u}
  refine ⟨C,hC,?_⟩
  intro Ω _ p n μ _ ξ δ hξ hp hu
  obtain ⟨A,hA⟩ := gaussian_factor_exists_of_boundedIndependent hξ
  exact ⟨A,hA,h μ ξ hξ hp hu A hA⟩

end SharpV9
