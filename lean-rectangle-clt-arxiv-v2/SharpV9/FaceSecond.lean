import SharpV9.WeightSecond

/-! Differentiation under the integral gives the second derivative of
each face density. Symmetry of the first derivative yields the remaining
permutation symmetry without an exchange of mixed limits. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def faceSecond (ℓ : ℝ) (ν : Measure (Faces p)) (x v w : Faces p) : Faces p :=
  fun i => ∫ z, weightSecond ℓ (x+z) v w i ∂ν

theorem faceSecond_symm (ℓ : ℝ) (ν : Measure (Faces p)) (x v w : Faces p) :
    faceSecond ℓ ν x v w = faceSecond ℓ ν x w v := by
  funext i
  apply integral_congr_ae
  filter_upwards with z
  unfold weightSecond shareCov
  rw [mul_comm v w,mul_comm (meanShift ℓ (x+z) v),mul_comm (rawScore ℓ (x+z) v i)]

theorem hessian_line (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (x v w : Faces p) (t : ℝ) (i : Face p) :
    HasDerivAt (fun r => (faceHessian ℓ ν (scoreLine x w r) *ᵥ v) i)
      (faceSecond ℓ ν (scoreLine x w t) v w i) t := by
  simp_rw [faceHessian_action ν hl]
  apply integrated_line ν x w t (weightAction_continuous ℓ v i)
    (weightSecond_cont ℓ v w i) (fun y => weightAction_norm hl y v i)
    (fun y => weightSecond_bound hl y v w i)
  exact fun z u => action_deriv (x:=fun r => scoreLine x w r+z) (scoreLine_deriv x w z u) ℓ v i

theorem hessian_curve (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) {c : ℝ → Faces p} {w : Faces p} (hc : HasDerivAt c w 0)
    (v : Faces p) (i : Face p) :
    HasDerivAt (fun r => (faceHessian ℓ ν (c r) *ᵥ v) i) (faceSecond ℓ ν (c 0) v w i) 0 := by
  have hb (x z : Faces p) : ‖faceSecond ℓ ν x v z i‖ ≤ (13*‖v‖/ℓ^3)*‖z‖ :=
    (norm_integral_le_of_norm_le_const (μ:=ν)
      (f:=fun u => weightSecond ℓ (x+u) v z i)
      (ae_of_all _ fun _ => weightSecond_bound hl _ _ _ _)).trans (by simp)
  refine tangent_deriv (line_Lipschitz (fun x => (faceHessian ℓ ν x *ᵥ v) i)
    (fun x w => faceSecond ℓ ν x v w i) (fun x z t => hessian_line ν hl x v z t i) hb) hc ?_
  simpa only [show scoreLine (c 0) w 0 = c 0 by simp [scoreLine]] using
    hessian_line ν hl (c 0) v w 0 i

theorem third_line (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w z : Faces p) :
    HasDerivAt (fun r => (faceHessian ℓ ν (scoreLine x w r) *ᵥ v) ⬝ᵥ z)
      (faceSecond ℓ ν x v w ⬝ᵥ z) 0 := by
  apply HasDerivAt.sum
  intro i _
  have hh := hessian_line ν hl x v w 0 i
  rw [show scoreLine x w 0 = x by simp [scoreLine]] at hh
  exact hh.mul_const _

theorem third_swap (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w z : Faces p) :
    faceSecond ℓ ν x v w ⬝ᵥ z = faceSecond ℓ ν x v z ⬝ᵥ w := by
  rw [faceSecond_symm ℓ ν x v w,faceSecond_symm ℓ ν x v z]
  have hh := third_line ν hl x w v z
  have he (r : ℝ) :
      (faceHessian ℓ ν (scoreLine x v r) *ᵥ w) ⬝ᵥ z =
      (faceHessian ℓ ν (scoreLine x v r) *ᵥ z) ⬝ᵥ w := by
    rw [dotProduct_comm, sym_swap (faceHessian_symm _ _ _),dotProduct_comm]
  simp_rw [he] at hh
  exact hh.unique (third_line ν hl x z v w)
end SharpV9
