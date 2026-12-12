import SharpV9.RawEnergy

/-! The score choice makes the integrated cost equal to K. Its upper
bound uses no log-concavity, and holds for any probability convolution. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem second_integrable (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w : Faces p) (i : Face p) :
    Integrable (fun z => weightSecond ℓ (x+z) v w i) ν :=
  (integrable_const _).mono'
    ((weightSecond_cont ℓ v w i).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => weightSecond_bound hl _ _ _ _)

def faceScoreD (ℓ : ℝ) (ν : Measure (Faces p)) (x v : Faces p) : Faces p :=
  fun i => (faceHessian ℓ ν x *ᵥ v) i / faceDensity ℓ ν x i

theorem raw_energy_integral (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) (i : Face p) :
    let a := faceScoreD ℓ ν x v
    Integrable (fun z => rawEnergy ℓ (x+z) v a i) ν ∧
    (∫ z, rawEnergy ℓ (x+z) v a i ∂ν) =
      2*(((faceHessian ℓ ν x *ᵥ v) i)^2 / faceDensity ℓ ν x i) - faceSecond ℓ ν x v v i := by
  intro a
  have ha := (action_integrable ν hl x v i).const_mul (4*a i)
  have hb := (weight_integrable ν hl x i).const_mul (2*(a i)^2)
  have hc := second_integrable ν hl x v v i
  refine ⟨(ha.sub hb).sub hc,?_⟩
  have hab : Integrable (fun z => 4*a i*weightAction ℓ (x+z) v i -
      2*(a i)^2*weight ℓ (x+z) i) ν := ha.sub hb
  unfold rawEnergy
  rw [integral_sub hab hc,integral_sub ha hb,integral_const_mul,integral_const_mul]
  change 4*a i*hessianAction ℓ ν x v i - 2*(a i)^2*faceDensity ℓ ν x i -
    faceSecond ℓ ν x v v i = _
  rw [←faceHessian_action ν hl]
  unfold a faceScoreD
  have hh := density_strict ν hl x i
  field_simp
  ring

theorem K_upper (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) :
    quad (Kform ℓ ν x) v ≤ 12/ℓ^2 * ∑ i, faceDensity ℓ ν x i * (v i)^2 := by
  let a := faceScoreD ℓ ν x v
  have hi (i : Face p) : Integrable (fun z => rawEnergy ℓ (x+z) v a i) ν :=
    (raw_energy_integral ν hl x v i).1
  have hj (i : Face p) := (weight_integrable ν hl x i).mul_const ((v i)^2)
  have hh := integral_mono (integrable_finset_sum Finset.univ (fun i _ => hi i))
    ((integrable_finset_sum Finset.univ (fun i _ => hj i)).const_mul (12/ℓ^2))
    (fun z => raw_energy_sum hl (x+z) v a)
  rw [integral_finset_sum _ (fun i _ => hi i),integral_const_mul,
    integral_finset_sum _ (fun i _ => hj i)] at hh
  simp only [a,fun i => (raw_energy_integral ν hl x v i).2,
    Finset.sum_sub_distrib,←Finset.mul_sum,integral_mul_const] at hh
  unfold Kform
  rw [curvature_quad,density_quad ν hl,full_quad ν hl]
  exact hh
end SharpV9
