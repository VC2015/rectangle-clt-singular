import SharpV9.PairBound

/-! Evaluate the covariance direction by Gaussian integration by parts.
The factor acts on the original p Gaussian coordinates. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix

theorem weight_moment_integrable (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p) (j : Fin p) :
    Integrable (fun z => z j * gaussWeight A t ℓ y i z) (standardGaussian p) := by
  have hm : Measurable (gaussWeight A t ℓ y i) :=
    ((weight_continuous ℓ i).comp (scoreNoise_cont A t y)).measurable
  have hb (z) : ‖gaussWeight A t ℓ y i z‖ ≤ 1/ℓ := by
    rw [Real.norm_eq_abs]
    exact (abs_of_pos (weight_bounds hl (scoreNoise A t y z) i).1).le.trans
      (weight_bounds hl _ _).2
  simpa only [mul_comm] using (standardGaussian_integrable_coordinate p j).bdd_mul
    hm.aestronglyMeasurable ⟨1/ℓ,hb⟩

theorem covariance_direction (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p) :
    Integrable (fun z => (factor A *ᵥ z) i * gaussWeight A t ℓ y i z) (standardGaussian p) ∧
    (∫ z, (factor A *ᵥ z) i * gaussWeight A t ℓ y i z ∂standardGaussian p) =
      Real.sqrt t * (faceHessian ℓ (noise A t) y * corr A) i i := by
  have he (z : Vector p) : (factor A *ᵥ z) i * gaussWeight A t ℓ y i z =
      ∑ j, factor A i j * (z j * gaussWeight A t ℓ y i z) := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
  have hi (j) := (weight_moment_integrable A t hl y i j).const_mul (factor A i j)
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => hi j),?_⟩
  rw [integral_finset_sum _ (fun j _ => hi j),corr,←Matrix.mul_assoc,
    Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,gaussWeight_stein A t hl y i j,Matrix.transpose_apply]
  ring

def covIntegrand (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (y v : Faces p) (z : Vector p) :=
  ∑ i, v i * ((factor A *ᵥ z) i * gaussWeight A t ℓ y i z)

theorem cov_integral (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y v : Faces p) :
    Integrable (covIntegrand A ℓ t y v) (standardGaussian p) ∧
    (∫ z, covIntegrand A ℓ t y v z ∂standardGaussian p) =
      Real.sqrt t * covDrift A ℓ t y v := by
  have hi (i) := (covariance_direction A t hl y i).1.const_mul (v i)
  unfold covIntegrand covDrift
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,(covariance_direction A t hl y i).2]
  ring

theorem cov_bound (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y v : Faces p) (z : Vector p) :
    |covIntegrand A ℓ t y v z| ≤ ‖v‖ * ‖A *ᵥ z‖ * rateSum ℓ (scoreNoise A t y z) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [←weight_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hv : |v i| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i
  have hg : |(factor A *ᵥ z) i| ≤ ‖A *ᵥ z‖ := by
    rw [factor_mul,←Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (signs_norm _)
  have hw := (weight_bounds hl (scoreNoise A t y z) i).1
  rw [←mul_assoc,abs_mul,abs_mul,gaussWeight,abs_of_pos hw]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hv hg (abs_nonneg _) (norm_nonneg _)) hw.le

end SharpV9
