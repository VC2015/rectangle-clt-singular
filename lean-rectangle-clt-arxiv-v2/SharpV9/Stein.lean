import SharpV9.TraceLoss
import RectangleCLT.GaussianStein
import RectangleCLT.GaussianNormalMap

/-! Pull the convolution back to the independent Gaussian coordinates.
Integration by parts gives a first moment under each logistic weight. -/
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

theorem factor_mul (A : Matrix (Fin p) (Fin p) ℝ) (x : Vector p) :
    factor A *ᵥ x = signs (A *ᵥ x) := by
  funext i
  cases hi : i.2 <;>
    simp [Matrix.mulVec,dotProduct,factor_entry,signs,normalDot,hi,Finset.sum_neg_distrib]

def scoreNoise (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (y : Faces p) (z : Vector p) :=
  y + Real.sqrt t • (factor A *ᵥ z)

theorem scoreNoise_cont (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (y : Faces p) :
    Continuous (scoreNoise A t y) :=
  continuous_const.add (continuous_const.smul (continuous_const.matrix_mulVec continuous_id))

theorem noise_pull (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (y : Faces p)
    {f : Faces p → ℝ} (hf : Continuous f) :
    (∫ z, f (y+z) ∂noise A t) = ∫ z, f (scoreNoise A t y z) ∂standardGaussian p := by
  have hg : Continuous (fun z : Vector p => f (y+signs z)) :=
    hf.comp (continuous_const.add signs_continuous)
  rw [noise,integral_map (f:=fun z => f (y+z)) signs_continuous.measurable.aemeasurable
    (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable,gaussianLaw,
    integral_map (measurable_mulVec _).aemeasurable hg.aestronglyMeasurable]
  simp only [interpolatedGaussianFactor, Matrix.smul_mulVec_assoc, signs_smul,scoreNoise,factor_mul]

theorem update_line (z : Vector p) (j : Fin p) (a : ℝ) :
    Function.update z j a = z + (a-z j) • (Pi.single j 1 : Vector p) := by
  funext k
  by_cases h : k = j
  · subst k; simp
  · simp [Function.update_of_ne h,Pi.single_eq_of_ne h]

theorem scoreNoise_update (A : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (y : Faces p) (z : Vector p) (j : Fin p) (a : ℝ) :
    scoreNoise A t y (Function.update z j a) =
      scoreLine (scoreNoise A t y z) (fun i => factor A i j) ((a-z j)*Real.sqrt t) := by
  rw [update_line]
  unfold scoreNoise scoreLine
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one,smul_add,←add_assoc]
  rw [smul_comm (Real.sqrt t) (a-z j),smul_smul]
  rfl
  
def gaussWeight (A : Matrix (Fin p) (Fin p) ℝ) (t ℓ : ℝ) (y : Faces p) (i : Face p) (z : Vector p) :=
  weight ℓ (scoreNoise A t y z) i

theorem gaussWeight_integral (A : Matrix (Fin p) (Fin p) ℝ) (t ℓ : ℝ)
    (y : Faces p) (i : Face p) :
    (∫ z, gaussWeight A t ℓ y i z ∂standardGaussian p) = faceDensity ℓ (noise A t) y i :=
  (noise_pull A t y (weight_continuous ℓ i)).symm

theorem gaussWeight_stein (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p) (j : Fin p) :
    (∫ z, z j * gaussWeight A t ℓ y i z ∂standardGaussian p) =
      Real.sqrt t * (faceHessian ℓ (noise A t) y * factor A) i j := by
  let v : Faces p := fun i => factor A i j
  let d := fun z => Real.sqrt t * weightAction ℓ (scoreNoise A t y z) v i
  have hm : Measurable (gaussWeight A t ℓ y i) :=
    ((weight_continuous ℓ i).comp (scoreNoise_cont A t y)).measurable
  have hd : Measurable d := measurable_const.mul
    ((weightAction_continuous ℓ v i).comp (scoreNoise_cont A t y)).measurable
  have hp (z : Vector p) : HasDerivAt (fun a => gaussWeight A t ℓ y i (Function.update z j a))
      (d z) (z j) := by
    let x := scoreNoise A t y z
    let X := fun a => scoreLine x v a
    have hx (k) : HasDerivAt (fun a => X a k) (v k) 0 := by
      simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v k)).const_add (x k))
    have hf := weight_deriv (x:=X) hx ℓ i
    have hr := ((hasDerivAt_id' (z j)).sub_const (z j)).mul_const (Real.sqrt t)
    have h0 : X 0 = x := by simp [X,scoreLine]
    simp only [h0] at hf
    simp only [one_mul] at hr
    have hf' : HasDerivAt (fun a => weight ℓ (X a) i) (weightAction ℓ x v i)
        ((z j-z j)*Real.sqrt t) := by simpa using hf
    have hh := hf'.comp (z j) hr
    simp only [gaussWeight,scoreNoise_update]
    rw [show d z = weightAction ℓ x v i * Real.sqrt t from mul_comm _ _]
    exact hh
  have hb (z) : |gaussWeight A t ℓ y i z| ≤ 1/ℓ := by
    rw [gaussWeight,abs_of_pos (weight_bounds hl _ i).1]
    exact (weight_bounds hl _ _).2
  have hb' (z) : |d z| ≤ |Real.sqrt t| * (1/ℓ*(3*‖v‖/ℓ)) := by
    unfold d
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using weightAction_norm hl (scoreNoise A t y z) v i) (abs_nonneg _)
  rw [standardGaussian_coordinate_stein j hp hm hd ⟨_,hb⟩ ⟨_,hb'⟩]
  have he : (faceHessian ℓ (noise A t) y * factor A) i j =
      (faceHessian ℓ (noise A t) y *ᵥ v) i := rfl
  rw [he,faceHessian_action _ hl,hessianAction,noise_pull A t y (weightAction_continuous ℓ v i)]
  exact integral_const_mul _ _
end SharpV9
