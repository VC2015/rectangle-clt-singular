import SharpV9.CurvatureTransfer

/-! The unsmoothed second derivative of a face weight consists of the
product of its two scores minus a covariance under the logistic shares. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def shareCov (ℓ : ℝ) (x v w : Faces p) :=
  meanShift ℓ x (v*w) - meanShift ℓ x v * meanShift ℓ x w

def rawScore (ℓ : ℝ) (x v : Faces p) (i : Face p) := v i - 2 * meanShift ℓ x v

def weightSecond (ℓ : ℝ) (x v w : Faces p) (i : Face p) :=
  weight ℓ x i * (rawScore ℓ x v i * rawScore ℓ x w i - 2*shareCov ℓ x v w) / ℓ^2

theorem mean_deriv {x : ℝ → Faces p} {t : ℝ} {w : Faces p}
    (hd : ∀ i, HasDerivAt (fun u => x u i) (w i) t) (ℓ : ℝ) (v : Faces p) :
    HasDerivAt (fun u => meanShift ℓ (x u) v) (shareCov ℓ (x t) v w/ℓ) t := by
  have ha (i : Face p) : HasDerivAt (fun u => share ℓ (x u) i * v i)
      (share ℓ (x t) i * (w i-meanShift ℓ (x t) w)/ℓ*v i) t := by
    convert ((((hd i).div_const ℓ).exp.mul (logistic_deriv_mean hd ℓ)).mul_const (v i)) using 1
    unfold share
    ring
  have he : shareCov ℓ (x t) v w/ℓ =
      ∑ i, share ℓ (x t) i * (w i-meanShift ℓ (x t) w)/ℓ*v i := by
    unfold shareCov
    rw [show meanShift ℓ (x t) v * meanShift ℓ (x t) w =
        ∑ i, share ℓ (x t) i*v i*meanShift ℓ (x t) w by
      rw [←Finset.sum_mul]; rfl]
    simp only [meanShift,Pi.mul_apply,←Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact HasDerivAt.sum fun i _ => ha i

theorem action_deriv {x : ℝ → Faces p} {t : ℝ} {w : Faces p}
    (hd : ∀ i, HasDerivAt (fun u => x u i) (w i) t) (ℓ : ℝ) (v : Faces p) (i : Face p) :
    HasDerivAt (fun u => weightAction ℓ (x u) v i) (weightSecond ℓ (x t) v w i) t := by
  convert ((weight_deriv hd ℓ i).mul
    (((mean_deriv hd ℓ v).const_mul 2).const_sub (v i))).div_const ℓ using 1
  unfold weightSecond weightAction rawScore
  ring

theorem weightSecond_cont (ℓ : ℝ) (v w : Faces p) (i : Face p) :
    Continuous (fun x => weightSecond ℓ x v w i) := by
  have hm (z : Faces p) : Continuous (fun x => meanShift ℓ x z) := by
    unfold meanShift share
    have hh := logistic_continuous (p:=p) ℓ
    fun_prop
  have hh := weight_continuous ℓ i
  unfold weightSecond rawScore shareCov
  fun_prop

theorem weightSecond_bound (hl : 0 < ℓ) (x v w : Faces p) (i : Face p) :
    ‖weightSecond ℓ x v w i‖ ≤ (13*‖v‖/ℓ^3)*‖w‖ := by
  have h1 (z : Faces p) : |rawScore ℓ x z i| ≤ 3*‖z‖ := by
    have ha := norm_le_pi_norm z i
    rw [Real.norm_eq_abs] at ha
    have hb := abs_sub (z i) (2*meanShift ℓ x z)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
    unfold rawScore
    linarith only [hb,ha,meanShift_bound ℓ x z]
  have h2 : |shareCov ℓ x v w| ≤ 2*(‖v‖*‖w‖) := by
    unfold shareCov
    apply (abs_sub _ _).trans
    rw [two_mul,abs_mul]
    exact add_le_add ((meanShift_bound ℓ x _).trans (norm_mul_le _ _))
      (mul_le_mul (meanShift_bound ℓ x _) (meanShift_bound ℓ x _) (abs_nonneg _) (norm_nonneg _))
  have h3 := abs_sub (rawScore ℓ x v i*rawScore ℓ x w i) (2*shareCov ℓ x v w)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
  have h4 := mul_le_mul (h1 v) (h1 w) (abs_nonneg _) (by positivity)
  rw [weightSecond,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hl _),abs_mul,
    abs_of_pos (weight_bounds hl x i).1]
  apply (div_le_div_of_nonneg_right (mul_le_mul (weight_bounds hl x i).2
    (show |rawScore ℓ x v i*rawScore ℓ x w i - 2*shareCov ℓ x v w| ≤ 13*‖v‖*‖w‖ by
      linarith only [h2,h3,h4]) (abs_nonneg _) (by positivity)) (sq_nonneg ℓ)).trans_eq
  ring
end SharpV9
