import SharpV9.TiltSquare

/-! Approximating one centered score for each direction suffices. The completed square supplies the reverse inequality at every test, with no attainment assumption. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

universe u

def ScoreApprox : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ m : TiltModel p, (∀ j, (m.A*m.A.transpose) j j = 1) →
    m.t ∈ Ioo (0:ℝ) (1/2) → ∀ v, ∀ ε : ℝ, 0 < ε →
      ∃ f : TestCore p, (∫ g, m.square v f g ∂standardGaussian p) < ε

theorem tilt_identity_of_score_approx (h : ScoreApprox) : TiltIdentity := by
  intro p hp A hu ℓ t hl ht x v i
  let m : TiltModel p := ⟨A,ℓ,t,x,i,hl⟩
  constructor
  · rintro _ ⟨f,rfl⟩
    exact curvature_lower_bound m v f
  intro z hz
  by_contra! hn
  obtain ⟨f,hf⟩ := h hp m hu ht v _ (sub_pos.mpr hn)
  have eq : tiltCost A ℓ t x v i f = weightedCurvature ℓ (noise A t) x v i +
      ∫ g, m.square v f g ∂standardGaussian p := (tilt_square m v f).2
  have he := hz (Set.mem_range_self f)
  rw [eq] at he
  linarith

theorem H1_of_score_approx (h : ScoreApprox) : H1Target.{u} :=
  H1_of_tilt_identity (tilt_identity_of_score_approx h)

theorem unrestricted_of_score_approx (h : ScoreApprox) : UnrestrictedCLT.{u} :=
  unrestricted_of_H1 (H1_of_score_approx h)

end SharpV9
