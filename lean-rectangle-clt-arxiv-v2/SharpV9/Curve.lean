import SharpV9.Solution

/-! Derivatives along lines suffice here. The uniform bound along a
segment controls the change caused by replacing a differentiable curve
by its tangent. This works for singular Gaussian laws as well. -/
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

open Filter Topology Asymptotics Matrix

theorem line_Lipschitz (g : Faces p → ℝ) (d : Faces p → Faces p → ℝ)
    (hd : ∀ x v t, HasDerivAt (fun u => g (scoreLine x v u)) (d (scoreLine x v t) v) t)
    {C : ℝ} (hb : ∀ x v, ‖d x v‖ ≤ C*‖v‖) (x y : Faces p) :
    ‖g x - g y‖ ≤ C*‖x-y‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t => g (scoreLine y (x-y) t)) (f':=fun t => d (scoreLine y (x-y) t) (x-y))
    (fun t _ => (hd y (x-y) t).hasDerivWithinAt) (fun _ _ => hb _ _)
  simpa only [scoreLine,one_smul,zero_smul,add_zero,add_sub_cancel] using h

theorem tangent_deriv {g : Faces p → ℝ} {C : ℝ}
    (hb : ∀ x y, ‖g x - g y‖ ≤ C*‖x-y‖)
    {y : ℝ → Faces p} {v : Faces p} (hy : HasDerivAt y v 0) {d : ℝ}
    (hd : HasDerivAt (fun t => g (scoreLine (y 0) v t)) d 0) :
    HasDerivAt (fun t => g (y t)) d 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hy hd ⊢
  simp only [zero_add] at hy hd ⊢
  have h0 : scoreLine (y 0) v 0 = y 0 := by simp [scoreLine]
  rw [h0] at hd
  have he : (fun h => g (y h) - g (scoreLine (y 0) v h)) =o[𝓝 (0:ℝ)] fun h => h := by
    apply IsBigO.trans_isLittleO _ hy
    apply isBigO_of_le' _ (c:=C)
    intro h
    rw [sub_sub]
    exact hb _ _
  apply (he.add hd).congr_left
  intro h
  abel

def gradValue (ℓ : ℝ) (ν : Measure (Faces p)) (x v : Faces p) :=
  ∑ i, faceDensity ℓ ν x i * v i

theorem gradValue_bound (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) :
    ‖gradValue ℓ ν x v‖ ≤ 1/ℓ * ‖v‖ := by
  rw [gradValue,Real.norm_eq_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i, faceDensity ℓ ν x i * ‖v‖)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (faceDensity_bounds ν hl x i).1,←Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (faceDensity_bounds ν hl x i).1
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (total_bound ν hl x) (norm_nonneg _)

theorem test_curve (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) {y : ℝ → Faces p} {v : Faces p} (hy : HasDerivAt y v 0) :
    HasDerivAt (fun t => test ℓ ν (y t)) (gradValue ℓ ν (y 0) v) 0 := by
  refine tangent_deriv (line_Lipschitz (test ℓ ν) (gradValue ℓ ν)
    (test_deriv ν hl) (gradValue_bound ν hl)) hy ?_
  have hd := test_deriv ν hl (y 0) v 0
  rw [show scoreLine (y 0) v 0 = y 0 by simp [scoreLine]] at hd
  exact hd

theorem density_curve (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) {y : ℝ → Faces p} {v : Faces p} (hy : HasDerivAt y v 0)
    (i : Face p) :
    HasDerivAt (fun t => faceDensity ℓ ν (y t) i) ((faceHessian ℓ ν (y 0) *ᵥ v) i) 0 := by
  have hb (x u : Faces p) : ‖(faceHessian ℓ ν x *ᵥ u) i‖ ≤ (1/ℓ * (3/ℓ))*‖u‖ := by
    rw [Real.norm_eq_abs]
    apply (hessian_bound ν hl x u i).trans
    apply (mul_le_mul_of_nonneg_right (faceDensity_bounds ν hl x i).2 (by positivity)).trans
    exact le_of_eq (by ring)
  have hd (x u : Faces p) (t : ℝ) :
      HasDerivAt (fun s => faceDensity ℓ ν (scoreLine x u s) i)
        ((faceHessian ℓ ν (scoreLine x u t) *ᵥ u) i) t := by
    rw [faceHessian_action ν hl]
    exact density_deriv ν hl x u t i
  refine tangent_deriv (line_Lipschitz (fun x => faceDensity ℓ ν x i)
    (fun x u => (faceHessian ℓ ν x *ᵥ u) i) hd hb) hy ?_
  have he := hd (y 0) v 0
  rw [show scoreLine (y 0) v 0 = y 0 by simp [scoreLine]] at he
  exact he

end SharpV9
