import SharpV9.Revision

/-! The smoothing argument closes the weak equation for the actual Gaussian tilt. The all-face outer increment and the two unrestricted rectangle bounds now follow without any additional comparison hypothesis. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

universe u

theorem weak_constancy (m : TiltModel p) : WeakConstancy m := by
  intro u hi he
  have hs := (stationary_iff m u).mpr he
  have hf := weak_flat_of_limit m hi hs (smooth_limit m hi)
  obtain ⟨a,ha⟩ := flat_constant (model_local m (hi.integrable (by norm_num))) hf
  exact ⟨a,(model_ac m).ae_le ha⟩

theorem generator_density (m : TiltModel p) :
    closure (Set.range m.L) = {u | inner (𝕜:=ℝ) u m.one = 0} :=
  tilted_closure m (weak_constancy m)

theorem tilt_liouville : TiltLiouville :=
  fun _ m _ _ => weak_constancy m

theorem tilt_identity : TiltIdentity :=
  tilt_identity_of_score_approx (score_approx_of_liouville tilt_liouville)

theorem appendix_H1 : H1Target.{u} :=
  revision_H1 tilt_identity

theorem theorem_one : UnrestrictedCLT.{u} :=
  unrestricted_of_H1 appendix_H1

theorem theorem_two (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ Poly.EnvelopeBound.{u} q C ∧
      PolynomialFourthBound.{u} q C ∧ Poly.CombinedBound.{u} q C :=
  polynomial_of_H1 appendix_H1 q hq

theorem sharp_bounded : ∃ U : ℝ, 0 < U ∧ SharpBound.{u} U := by
  obtain ⟨B,c,D,_,hc,hD,h⟩ := appendix_H1.{u}
  exact ⟨_,sharpConstant_pos B c D,sharpBound_of_H1 hc hD h⟩

end SharpV9
