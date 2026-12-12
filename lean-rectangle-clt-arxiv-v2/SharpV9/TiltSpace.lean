import SharpV9.ScoreApprox
import Mathlib.MeasureTheory.Function.L2Space

/-! Use the unnormalized tilted law. Multiplying it by a positive constant preserves orthogonality and the closed generator range. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped InnerProductSpace
variable (m : TiltModel p)

def TiltModel.μ := (standardGaussian p).withDensity (fun g => ENNReal.ofReal (m.W g))

instance model_finite : IsFiniteMeasure m.μ := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ : Vector p, ENNReal.ofReal (1/m.ℓ) ∂standardGaussian p :=
      lintegral_mono fun g => ENNReal.ofReal_le_ofReal (weight_bounds m.hl (m.y g) m.i).2
    _ < ⊤ := by simp

theorem model_integral (F : Vector p → ℝ) :
    (∫ g, F g ∂m.μ) = ∫ g, m.W g * F g ∂standardGaussian p := by
  unfold TiltModel.μ
  rw [integral_withDensity_eq_integral_toReal_smul (model_drift m).cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext g
  rw [ENNReal.toReal_ofReal (show 0 ≤ m.W g from (weight_bounds m.hl (m.y g) m.i).1.le)]
  rfl

theorem generator_mean (f : TestCore p) : (∫ g, generator m.b f g ∂m.μ) = 0 := by
  rw [model_integral]
  have h := generator_ibp (model_drift m) f (φ:=fun _ => 1) (d:=fun _ _ => 0)
    continuous_const (fun _ => continuous_const) (fun _ _ => hasDerivAt_const _ _)
  simpa using h

theorem score_mean (v : Faces p) : (∫ g, m.centered v g ∂m.μ) = 0 := by
  rw [model_integral]
  have eq (g : Vector p) : m.W g * m.centered v g =
      weightAction m.ℓ (m.y g) v m.i - m.a v * weight m.ℓ (m.y g) m.i := by
    unfold TiltModel.centered TiltModel.S weightAction rawScore
    rw [mul_sub,←mul_div_assoc,mul_comm (m.W g) (m.a v)]
    rfl
  simp_rw [eq]
  have h : Continuous (fun y => weightAction m.ℓ y v m.i - m.a v * weight m.ℓ y m.i) :=
    (weightAction_continuous m.ℓ v m.i).sub (continuous_const.mul (weight_continuous m.ℓ m.i))
  unfold TiltModel.y
  rw [←noise_pull m.A m.t m.x h]
  let ν := noise m.A m.t
  rw [integral_sub (action_integrable ν m.hl m.x v m.i)
    ((weight_integrable ν m.hl m.x m.i).const_mul (m.a v)),integral_const_mul]
  change hessianAction m.ℓ ν m.x v m.i - m.a v * faceDensity m.ℓ ν m.x m.i = 0
  rw [←faceHessian_action ν m.hl]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (density_strict ν m.hl m.x m.i).ne').symm

theorem generator_mem (f : TestCore p) : MemLp (generator m.b f) 2 m.μ := by
  have h := generator_compact (model_drift m) f
  obtain ⟨C,hC⟩ := h.supp.exists_bound_of_continuous h.cont
  exact MemLp.of_bound h.cont.aestronglyMeasurable C (ae_of_all _ hC)

theorem score_mem (v : Faces p) : MemLp (m.centered v) 2 m.μ := by
  have h : Continuous (m.centered v) := (model_S_cont m v).sub continuous_const
  refine MemLp.of_bound h.aestronglyMeasurable ((‖v‖+2*‖v‖)/m.ℓ + ‖m.a v‖) (ae_of_all _ fun g => ?_)
  refine (norm_sub_le (m.S v g) (m.a v)).trans (add_le_add_right ?_ _)
  unfold TiltModel.S rawScore
  rw [norm_div,Real.norm_of_nonneg m.hl.le]
  apply div_le_div_of_nonneg_right _ m.hl.le
  refine (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) ?_)
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (meanShift_bound _ _ _) (by norm_num)

end SharpV9
