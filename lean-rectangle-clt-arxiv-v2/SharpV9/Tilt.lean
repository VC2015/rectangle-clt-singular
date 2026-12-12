import SharpV9.Stein

/-! A coordinate tilt translates the scores by exactly one column
of the Gaussian factor, multiplied by the heat scale. -/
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

open Matrix FaceSmoother

theorem gaussian_tilt (g : Vector p → ℝ) (j : Fin p) (u : ℝ) :
    (∫ z, Real.exp (u*z j)*g z ∂standardGaussian p) =
      Real.exp (u^2/2) * ∫ z, g (z + (Pi.single j u : Vector p)) ∂standardGaussian p := by
  let d : Vector p := Pi.single j u
  have hn : vectorNormSq d = u^2 := by simp [d,vectorNormSq,Pi.single_apply,ite_pow]
  have hf (z : Vector p) : faceDot d z = u*z j := by
    simp [d,faceDot,Pi.single_apply,ite_mul]
  rw [standardGaussian_integral_density_mul,standardGaussian_integral_density_mul,
    ← integral_const_mul, ← integral_add_right_eq_self
      (fun z : Vector p => standardGaussianDensity p z * (Real.exp (u*z j)*g z)) d]
  apply integral_congr_ae
  filter_upwards with z
  rw [standardGaussianDensity_translate,hf,hn,Pi.add_apply,show d j = u by simp [d]]
  have he : Real.exp (-(u*z j)-u^2/2)*Real.exp (u*(z j+u)) = Real.exp (u^2/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [←he]
  change _ = _ * (standardGaussianDensity p z * g (z+d))
  ring

theorem scoreNoise_add (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    (y : Faces p) (z d : Vector p) :
    scoreNoise A t y (z+d) = scoreNoise A t (scoreNoise A t y d) z := by
  simp only [scoreNoise,Matrix.mulVec_add,smul_add]
  abel

theorem gaussWeight_exp (A : Matrix (Fin p) (Fin p) ℝ)
    {t ℓ τ : ℝ} (hl : 0 < ℓ) (ha : Admissible ℓ 1 τ (noise A t))
    (y : Faces p) (i : Face p) (j : Fin p) (u : ℝ) :
    Integrable (fun z => Real.exp (u*z j)*gaussWeight A t ℓ y i z) (standardGaussian p) ∧
    (∫ z, Real.exp (u*z j)*gaussWeight A t ℓ y i z ∂standardGaussian p) ≤
      Real.exp (u^2/2) * (4*(2*(p:ℝ))^3) := by
  let x := scoreNoise A t y (Pi.single j u)
  have h : (∫ z, Real.exp (u*z j)*gaussWeight A t ℓ y i z ∂standardGaussian p) =
      Real.exp (u^2/2) * faceDensity ℓ (noise A t) x i := by
    rw [gaussian_tilt,←gaussWeight_integral]
    simp only [gaussWeight,scoreNoise_add,x]
  refine ⟨?_,?_⟩
  · by_contra hn
    rw [integral_undef hn] at h
    exact (mul_pos (Real.exp_pos (u^2/2)) (density_strict (noise A t) hl x i)).ne h
  · rw [h]
    exact mul_le_mul_of_nonneg_left (by simpa using ha.2.2.2 x i) (Real.exp_pos _).le

end SharpV9
