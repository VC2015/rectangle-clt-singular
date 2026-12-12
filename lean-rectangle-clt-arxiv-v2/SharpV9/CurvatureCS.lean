import SharpV9.EnergyUpper
import Mathlib.Algebra.QuadraticDiscriminant

/-! We use the density-weighted log-curvature. The discriminant argument
bounds mixed directions without dividing by a possibly vanishing curvature. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def mixedCurv (ℓ : ℝ) (ν : Measure (Faces p)) (x v w : Faces p) (i : Face p) :=
  (faceHessian ℓ ν x *ᵥ v) i * (faceHessian ℓ ν x *ᵥ w) i / faceDensity ℓ ν x i -
    faceSecond ℓ ν x v w i

theorem second_linear (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w u : Faces p) (a : ℝ) (i : Face p) :
    faceSecond ℓ ν x u (a • v+w) i =
      a * faceSecond ℓ ν x u v i + faceSecond ℓ ν x u w i := by
  rw [←dot_face (faceSecond ℓ ν x u (a • v+w)) i,third_swap ν hl,dotProduct_add,
    dotProduct_smul,smul_eq_mul,third_swap ν hl _ _ _ v,third_swap ν hl _ _ _ w,dot_face,dot_face]

theorem mixed_bound (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w : Faces p) (i : Face p) (hc : ∀ u, 0 ≤ weightedCurvature ℓ ν x u i) :
    mixedCurv ℓ ν x v w i ^ 2 ≤ weightedCurvature ℓ ν x v i * weightedCurvature ℓ ν x w i := by
  have h : ∀ a : ℝ, 0 ≤ weightedCurvature ℓ ν x v i * (a*a) +
      2*mixedCurv ℓ ν x v w i*a + weightedCurvature ℓ ν x w i := by
    intro a
    apply (hc (a • v+w)).trans_eq
    unfold weightedCurvature mixedCurv
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      second_linear ν hl,faceSecond_symm _ _ _ (a • v+w) v,
      faceSecond_symm _ _ _ (a • v+w) w,second_linear ν hl,second_linear ν hl,
      faceSecond_symm _ _ _ w v]
    ring
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith only [hh]

theorem curvature_sup (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) (i : Face p) :
    weightedCurvature ℓ ν x v i ≤ faceDensity ℓ ν x i * (12*(‖v‖/ℓ)^2) := by
  let a := faceScoreD ℓ ν x v
  obtain ⟨hi,he⟩ := raw_energy_integral ν hl x v i
  have hh := integral_mono hi ((weight_integrable ν hl x i).mul_const (12*(‖v‖/ℓ)^2))
    (by
      intro z
      apply (raw_energy_le hl (x+z) v a i).trans
      have hb := norm_le_pi_norm v i
      rw [Real.norm_eq_abs] at hb
      have hh := ((le_abs_self _).trans (meanShift_bound ℓ (x+z) (v*v))).trans (norm_mul_le v v)
      have h1 := sq_le_sq.mpr (hb.trans (le_abs_self _))
      have h2 : 2*(v i)^2 + 10*meanShift ℓ (x+z) (v*v) ≤ 12*‖v‖^2 := by
        linarith only [hh,h1]
      apply (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity : 0 ≤ 1/ℓ^2)
        (weight_bounds hl _ _).1.le)).trans_eq
      ring)
  rw [he,integral_mul_const] at hh
  unfold weightedCurvature
  exact le_trans (sub_le_sub_right (le_mul_of_one_le_left
    (div_nonneg (sq_nonneg _) (density_strict ν hl x i).le) (by norm_num : (1:ℝ) ≤ 2)) _) hh
end SharpV9
