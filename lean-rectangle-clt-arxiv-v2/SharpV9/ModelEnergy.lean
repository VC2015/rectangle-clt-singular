import SharpV9.TiltModel

/-! The Gaussian part of the potential contributes the gradient penalty. Its remaining Hessian is the categorical covariance pulled back by the noise map. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

variable (m : TiltModel p)

def TiltModel.T (u : Vector p) := Real.sqrt m.t • (factor m.A *ᵥ u)

theorem model_symm (v w : Faces p) (g : Vector p) : m.D v w g = m.D w v g := by
  unfold TiltModel.D shareCov
  rw [mul_comm v w, mul_comm (meanShift _ _ v)]

theorem model_center (v w : Faces p) (g : Vector p) :
    m.D v w g = ∑ i, (2/m.ℓ^2 * share m.ℓ (m.y g) i *
      (v i - meanShift m.ℓ (m.y g) v)) * w i := by
  unfold TiltModel.D shareCov
  let a := meanShift m.ℓ (m.y g) v
  change 2/m.ℓ^2 * ((∑ i, share m.ℓ (m.y g) i * (v*w) i) -
    a * ∑ i, share m.ℓ (m.y g) i * w i) = _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply]
  unfold a
  ring

theorem model_expand (v : Faces p) (u : Vector p) (g : Vector p) :
    m.D v (m.T u) g = ∑ j, u j * m.D v (m.col j) g := by
  have he (i : Face p) : m.T u i = ∑ j, u j * m.col j i := by
    simp only [TiltModel.T,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum,TiltModel.col]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [model_center,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => by ring

theorem model_add (v w z : Faces p) (g : Vector p) :
    m.D v (w+z) g = m.D v w g + m.D v z g := by
  simp only [model_center, Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem model_quad (v w : Faces p) (g : Vector p) :
    m.D (v+w) (v+w) g = m.D v v g + 2*m.D v w g + m.D w w g := by
  rw [model_add, model_symm m (v+w) v,model_symm m (v+w) w,model_add,model_add,model_symm m w v]
  ring

theorem model_energy (f : TestCore p) (g : Vector p) :
    bochnerEnergy m.V f g = corePenalty f g + m.D (m.T (coreGrad f g)) (m.T (coreGrad f g)) g := by
  rw [model_expand]
  unfold corePenalty bochnerEnergy
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [model_symm m (m.T _) (m.col j), model_expand]
  have e (k : Fin p) : m.V j k g * pd k f.val g =
      coreGrad f g k * m.D (m.col j) (m.col k) g +
        (Pi.single j (1:ℝ) : Vector p) k * coreGrad f g k := by
    rw [TiltModel.V, model_symm m (m.col k) (m.col j)]
    change (_ + _) * coreGrad f g k = _
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold pd coreGrad
  ring

end SharpV9
