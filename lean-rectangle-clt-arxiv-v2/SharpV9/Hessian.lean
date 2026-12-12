import SharpV9.Gradient

/-! The Hessian used in the heat equation is the derivative of the
actual face densities. A test vector of row signs converts the bound
on directions to the required sum of absolute entries. -/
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

def faceHessian (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p) :
    Matrix (Face p) (Face p) ℝ :=
  Matrix.of (fun i j => hessianAction ℓ ν x (Pi.single j 1) i)

theorem weight_single (ℓ : ℝ) (x : Faces p) (i j : Face p) :
    weightAction ℓ x (Pi.single j 1) i =
    weight ℓ x i * ((if i=j then 1 else 0) - 2*share ℓ x j)/ℓ := by
  simp [weightAction,meanShift,Pi.single_apply,mul_ite]

theorem faceHessian_symm (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p) :
    (faceHessian ℓ ν x).IsSymm := by
  apply Matrix.ext
  intro i j
  simp only [faceHessian, Matrix.transpose_apply, Matrix.of_apply,hessianAction]
  apply integral_congr_ae
  filter_upwards with z
  by_cases he : i=j
  · rw [he]
  rw [weight_single,weight_single,if_neg he,if_neg (Ne.symm he)]
  unfold weight share
  ring

theorem weight_expand (ℓ : ℝ) (x v : Faces p) (i : Face p) :
    ∑ j, weightAction ℓ x (Pi.single j 1) i * v j = weightAction ℓ x v i := by
  simp_rw [weight_single]
  simp only [div_mul_eq_mul_div,mul_assoc,sub_mul,ite_mul,one_mul,zero_mul,
    ← Finset.sum_div,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,weightAction,meanShift]

theorem action_integrable (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) (i : Face p) :
    Integrable (fun z => weightAction ℓ (x+z) v i) ν := by
  exact (integrable_const (1/ℓ*(3*‖v‖/ℓ))).mono'
    ((weightAction_continuous ℓ v i).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => weightAction_norm hl _ v i)

theorem faceHessian_action (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) :
    faceHessian ℓ ν x *ᵥ v = hessianAction ℓ ν x v := by
  funext i
  simp only [faceHessian,mulVec,dotProduct,Matrix.of_apply,hessianAction]
  simp_rw [← integral_mul_const]
  rw [← integral_finset_sum _ (fun j _ => (action_integrable ν hl x (Pi.single j 1) i).mul_const (v j))]
  simp only [weight_expand]

theorem hessian_bound (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) (i : Face p) :
    |(faceHessian ℓ ν x *ᵥ v) i| ≤ faceDensity ℓ ν x i * (3*‖v‖/ℓ) := by
  rw [faceHessian_action ν hl,hessianAction,faceDensity,←integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono (action_integrable ν hl x v i).abs
    ((weight_integrable ν hl x i).mul_const _) (fun _ => weightAction_bound hl _ _ _)

theorem hessian_row (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (i : Face p) :
    ∑ j, |faceHessian ℓ ν x i j| ≤ faceDensity ℓ ν x i * (3/ℓ) := by
  let H := faceHessian ℓ ν x
  let v : Faces p := fun j => if 0 ≤ H i j then 1 else -1
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold v
    split_ifs <;> simp
  have he : ∑ j, |H i j| = (H *ᵥ v) i := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ H i j
    · simp [v,h,abs_of_nonneg h]
    · simp [v,h,abs_of_neg (lt_of_not_ge h)]
  rw [he]
  apply (le_abs_self _).trans
  apply (hessian_bound ν hl x v i).trans
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hl.le)
    (faceDensity_bounds ν hl x i).1

theorem scaled_row (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ l : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x : Faces p) (i : Face p) :
    ∑ j, |l * faceHessian ℓ ν x i j| ≤ (faceDensity ℓ ν x i + τ)/3 := by
  simp only [abs_mul,←Finset.mul_sum]
  apply (mul_le_mul hd (hessian_row ν hl x i) (by positivity) (by positivity)).trans
  rw [show ℓ/9*(faceDensity ℓ ν x i*(3/ℓ)) = faceDensity ℓ ν x i/3 by field_simp; ring]
  linarith

end SharpV9
