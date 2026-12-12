import SharpV9.ResponseCompare

/-! Only the unperturbed Gaussian convolution occurs in the hypotheses
below. The Hessian of q determines K, so the two local estimates will use
exactly the same quadratic form. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def curvatureForm (ℓ : ℝ) (ν : Measure (Faces p))
    (Q : Faces p → Matrix (Face p) (Face p) ℝ) (x : Faces p) :=
  (2:ℝ) • fullMatrix ℓ ν x - Q x

structure CurvatureData (ℓ ε : ℝ) (ν : Measure (Faces p))
    (Q : Faces p → Matrix (Face p) (Face p) ℝ) : Prop where
  continuous : ∀ i j, Continuous (fun x => Q x i j)
  symm : ∀ x, (Q x).IsSymm
  deriv : ∀ (c : ℝ → Faces p) (z : Faces p), HasDerivAt c z 0 →
    HasDerivAt (fun t => totalGradient ℓ ν (c t)) (Q (c 0) *ᵥ z) 0
  energy : ∀ x, EnergyBounds ℓ ν x (curvatureForm ℓ ν Q x)
  third : ∀ x z v, ∃ a, HasDerivAt (fun r => quad (faceHessian ℓ ν (scoreLine x z r)) v) a 0 ∧
    |a| ≤ ‖z‖ * quad (curvatureForm ℓ ν Q x) v
  stable : ∀ x y, ‖y-x‖ ≤ ε*ℓ → ∀ v,
    quad (curvatureForm ℓ ν Q y) v ≤ 2*quad (curvatureForm ℓ ν Q x) v ∧
    |quad (Q y) v - quad (Q x) v| ≤ quad (curvatureForm ℓ ν Q x) v/4

theorem curvature_quad (ν : Measure (Faces p)) (ℓ : ℝ)
    (Q : Faces p → Matrix (Face p) (Face p) ℝ) (x v : Faces p) :
    quad (curvatureForm ℓ ν Q x) v = 2*quad (fullMatrix ℓ ν x) v - quad (Q x) v := by
  simp only [curvatureForm,quad,sub_mulVec,smul_mulVec_assoc,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem polar_bound {H K : Matrix (Face p) (Face p) ℝ} (hs : H.IsSymm)
    {C : ℝ} (ha : ∀ v, |quad H v| ≤ C * quad K v) (u v : Faces p) :
    |u ⬝ᵥ (H *ᵥ v)| ≤ C * (quad K u + quad K v)/2 := by
  have h1 : quad H (u+v) - quad H (u-v) = 4*(u ⬝ᵥ (H *ᵥ v)) := by
    change (H *ᵥ (u+v)) ⬝ᵥ (u+v) - (H *ᵥ (u-v)) ⬝ᵥ (u-v) = _
    rw [dotProduct_comm (H *ᵥ (u+v)),dotProduct_comm (H *ᵥ (u-v))]
    simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
    rw [sym_swap hs v u]
    ring
  have h2 : quad K (u+v) + quad K (u-v) = 2*quad K u + 2*quad K v := by
    simp only [quad,mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply,Finset.mul_sum,
      ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := (abs_sub _ _).trans (add_le_add (ha (u+v)) (ha (u-v)))
  rw [h1,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),←mul_add,h2] at h3
  linarith only [h3]

theorem base_change (ν : Measure (Faces p)) {ε : ℝ}
    {Q : Faces p → Matrix (Face p) (Face p) ℝ} (hc : CurvatureData ℓ ε ν Q)
    {x y : Faces p} (hxy : ‖y-x‖ ≤ ε*ℓ) (w u : Faces p) :
    |w ⬝ᵥ ((faceHessian ℓ ν y - faceHessian ℓ ν x) *ᵥ u)| ≤
      ‖y-x‖ * (quad (curvatureForm ℓ ν Q x) w + quad (curvatureForm ℓ ν Q x) u) := by
  rw [show ‖y-x‖ * (quad (curvatureForm ℓ ν Q x) w + quad (curvatureForm ℓ ν Q x) u) =
    2*‖y-x‖*(quad (curvatureForm ℓ ν Q x) w + quad (curvatureForm ℓ ν Q x) u)/2 by ring]
  apply polar_bound ((faceHessian_symm _ _ _).sub (faceHessian_symm _ _ _))
  intro v
  let g (z : Faces p) := quad (faceHessian ℓ ν z) v
  have h (r : ℝ) : ∃ a, HasDerivAt (fun t => g (scoreLine x (y-x) t)) a r ∧
      |a| ≤ ‖y-x‖ * quad (curvatureForm ℓ ν Q (scoreLine x (y-x) r)) v := by
    obtain ⟨a,ha,hb⟩ := hc.third (scoreLine x (y-x) r) (y-x) v
    exact ⟨a,line_at g x (y-x) r ha,hb⟩
  choose d hd hb using h
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t => g (scoreLine x (y-x) t)) (f':=d)
    (fun t _ => (hd t).hasDerivWithinAt) (C:=2*‖y-x‖*quad (curvatureForm ℓ ν Q x) v)
    (by
      intro r hr
      have hs : ‖scoreLine x (y-x) r-x‖ ≤ ε*ℓ := by
        rw [scoreLine,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans hxy
      rw [Real.norm_eq_abs]
      apply (hb r).trans
      linarith only [mul_le_mul_of_nonneg_left (hc.stable x _ hs v).1 (norm_nonneg (y-x))])
  have he : quad (faceHessian ℓ ν y - faceHessian ℓ ν x) v = g y - g x := by
    simp only [quad,g,sub_mulVec,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  simpa only [scoreLine,one_smul,zero_smul,add_zero,add_sub_cancel,Real.norm_eq_abs] using hm
end SharpV9
