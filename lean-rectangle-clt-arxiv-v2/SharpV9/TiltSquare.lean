import SharpV9.ModelCross

/-! Completing the square separates the exact curvature from a nonnegative generator approximation error. All integrals here use the unnormalized face weight. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

variable (m : TiltModel p) (v : Faces p) (f : TestCore p)

def TiltModel.square (g : Vector p) := m.W g * (generator m.b f g + m.centered v g)^2

def TiltModel.boch (g : Vector p) := m.W g * ((generator m.b f g)^2 - bochnerEnergy m.V f g)

theorem model_boch :
    Integrable (m.boch f) (standardGaussian p) ∧ (∫ g, m.boch f g ∂standardGaussian p) = 0 :=
  bochner_identity (model_drift m) (model_V_cont m) (model_b_deriv m) f

theorem model_square (g : Vector p) :
    m.square v f g = tiltIntegrand m.A m.ℓ m.t m.x v m.i f g + m.boch f g +
      2 * m.cross v f g - m.offset v (m.y g) := by
  let w := m.T (coreGrad f g)
  change m.square v f g = m.W g * (m.D (v+w) (v+w) g + corePenalty f g) +
    m.boch f g + 2 * m.cross v f g - m.offset v (m.y g)
  rw [model_quad]
  unfold TiltModel.boch TiltModel.cross TiltModel.square
  rw [model_energy]
  have hw : weightAction m.ℓ (m.y g) v m.i = m.W g * m.S v g := by
    unfold TiltModel.S rawScore weightAction
    rw [←mul_div_assoc]
    rfl
  have hs : weightSecond m.ℓ (m.y g) v v m.i = m.W g * ((m.S v g)^2 - m.D v v g) := by
    unfold weightSecond TiltModel.S TiltModel.D
    change m.W g * _ / _ = _
    ring
  unfold TiltModel.offset TiltModel.centered w
  rw [hw,hs, show weight m.ℓ (m.y g) m.i = m.W g from rfl]
  ring

theorem tilt_square :
    Integrable (m.square v f) (standardGaussian p) ∧
    tiltCost m.A m.ℓ m.t m.x v m.i f =
      weightedCurvature m.ℓ (noise m.A m.t) m.x v m.i +
      ∫ g, m.square v f g ∂standardGaussian p := by
  obtain ⟨ib,hb⟩ := model_boch m f
  obtain ⟨ic,hc⟩ := model_cross m v f
  obtain ⟨io,ho⟩ := model_offset m v
  have it := tilt_integrable m.A m.hl m.t m.x v m.i f
  let F := tiltIntegrand m.A m.ℓ m.t m.x v m.i f
  have iu : Integrable (fun g => F g + m.boch f g) (standardGaussian p) := it.add ib
  have iw : Integrable (fun g => F g + m.boch f g + 2*m.cross v f g) (standardGaussian p) :=
    iu.add (ic.const_mul 2)
  rw [funext (model_square m v f)]
  refine ⟨iw.sub io,?_⟩
  rw [integral_sub iw io,integral_add iu (ic.const_mul 2),integral_add it ib,
    integral_const_mul,hb,hc,ho]
  unfold tiltCost
  ring

theorem curvature_lower_bound :
    weightedCurvature m.ℓ (noise m.A m.t) m.x v m.i ≤ tiltCost m.A m.ℓ m.t m.x v m.i f := by
  rw [(tilt_square m v f).2]
  exact le_add_of_nonneg_right (integral_nonneg fun g =>
    mul_nonneg (weight_bounds m.hl (m.y g) m.i).1.le (sq_nonneg _))

end SharpV9
