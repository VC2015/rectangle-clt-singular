import SharpV9.ModelEnergy

/-! The mixed term of the square involves a centered directional score. Its derivative is the mixed categorical covariance. The constant term integrates to the weighted face curvature. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

variable (m : TiltModel p) (v : Faces p)

def TiltModel.a := faceScoreD m.ℓ (noise m.A m.t) m.x v m.i
def TiltModel.centered (g : Vector p) := m.S v g - m.a v
def TiltModel.cross (f : TestCore p) (g : Vector p) :=
  m.W g * (generator m.b f g * m.centered v g - m.D v (m.T (coreGrad f g)) g)

theorem model_cross (f : TestCore p) :
    Integrable (m.cross v f) (standardGaussian p) ∧
    (∫ g, m.cross v f g ∂standardGaussian p) = 0 := by
  let d := fun j g => -m.D v (m.col j) g
  have hd (j) : Continuous (d j) := (model_D_cont m v _).neg
  have hc : Continuous (m.centered v) := (model_S_cont m v).sub continuous_const
  have he : m.cross v f = fun g => m.W g * (generator m.b f g * m.centered v g +
      ∑ j, pd j f.val g * d j g) := by
    funext g
    simp only [TiltModel.cross,model_expand,d,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl
  rw [he]
  have h := model_drift m
  exact ⟨compact_int (mul_compact h.cont (compact_add
    (compact_mul (generator_compact h f) hc)
    (compact_sum _ fun j => compact_mul (compact_pd f j) (hd j)))),
    generator_ibp h f hc hd (fun j g => (model_score_deriv m v j g).sub_const (m.a v))⟩

def TiltModel.offset (y : Faces p) :=
  2*m.a v*weightAction m.ℓ y v m.i - (m.a v)^2*weight m.ℓ y m.i - weightSecond m.ℓ y v v m.i

theorem model_offset :
    Integrable (fun g => m.offset v (m.y g)) (standardGaussian p) ∧
    (∫ g, m.offset v (m.y g) ∂standardGaussian p) =
      weightedCurvature m.ℓ (noise m.A m.t) m.x v m.i := by
  have hy : Continuous m.y := scoreNoise_cont _ _ _
  have ha := weightAction_continuous m.ℓ v m.i
  have hb := weight_continuous m.ℓ m.i
  have hc := weightSecond_cont m.ℓ v v m.i
  constructor
  · have ia : Integrable (fun g => weightAction m.ℓ (m.y g) v m.i) (standardGaussian p) :=
      (integrable_const _).mono' (ha.comp hy).aestronglyMeasurable
        (ae_of_all _ fun _ => weightAction_norm m.hl _ _ _)
    have ib : Integrable m.W (standardGaussian p) := by
      refine (integrable_const (1/m.ℓ)).mono' (model_drift m).cont.aestronglyMeasurable
        (ae_of_all _ fun g => ?_)
      change ‖weight m.ℓ (m.y g) m.i‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos (weight_bounds m.hl _ _).1]
      exact (weight_bounds m.hl _ _).2
    have ic : Integrable (fun g => weightSecond m.ℓ (m.y g) v v m.i) (standardGaussian p) :=
      (integrable_const _).mono' (hc.comp hy).aestronglyMeasurable
        (ae_of_all _ fun _ => weightSecond_bound m.hl _ _ _ _)
    exact ((ia.const_mul (2*m.a v)).sub (ib.const_mul ((m.a v)^2))).sub ic
  have h : Continuous (m.offset v) :=
    ((continuous_const.mul ha).sub (continuous_const.mul hb)).sub hc
  unfold TiltModel.y
  rw [←noise_pull m.A m.t m.x h]
  let ν := noise m.A m.t
  have ia := (action_integrable ν m.hl m.x v m.i).const_mul (2*m.a v)
  have ib := (weight_integrable ν m.hl m.x m.i).const_mul ((m.a v)^2)
  have ic := second_integrable ν m.hl m.x v v m.i
  have iab : Integrable (fun z => 2*m.a v*weightAction m.ℓ (m.x+z) v m.i -
      (m.a v)^2*weight m.ℓ (m.x+z) m.i) ν := ia.sub ib
  unfold TiltModel.offset
  rw [integral_sub iab ic,integral_sub ia ib,integral_const_mul,integral_const_mul]
  change 2*m.a v*hessianAction m.ℓ ν m.x v m.i - (m.a v)^2*faceDensity m.ℓ ν m.x m.i -
    faceSecond m.ℓ ν m.x v v m.i = weightedCurvature m.ℓ ν m.x v m.i
  rw [←faceHessian_action ν m.hl]
  unfold TiltModel.a faceScoreD weightedCurvature
  have hh := density_strict ν m.hl m.x m.i
  unfold ν at *
  field_simp
  ring

end SharpV9
