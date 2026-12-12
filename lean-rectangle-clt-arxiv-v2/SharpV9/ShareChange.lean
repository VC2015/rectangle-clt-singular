import SharpV9.FormStability
import SharpV9.Variational

/-! A common center compares the two categorical variances directly.
The null face at zero is included in the centered second moment. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def centeredShares (ℓ : ℝ) (x v : Faces p) (a : ℝ) :=
  logistic ℓ x * a^2 + ∑ i, share ℓ x i * (v i - a)^2

theorem center_formula (ℓ : ℝ) (x v : Faces p) (a : ℝ) :
    centeredShares ℓ x v a = shareCov ℓ x v v + (a - meanShift ℓ x v)^2 := by
  have he : (∑ i, share ℓ x i * (v i-a)^2) =
      meanShift ℓ x (v*v) - 2*a*meanShift ℓ x v + (∑ i, share ℓ x i)*a^2 := by
    simp only [meanShift,Pi.mul_apply,Finset.mul_sum,Finset.sum_mul,
      ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold centeredShares shareCov
  rw [he,share_total]
  ring

theorem shareCov_nonneg (ℓ : ℝ) (x v : Faces p) : 0 ≤ shareCov ℓ x v v := by
  unfold shareCov
  linarith only [share_variance ℓ x v]

theorem variance_translate (hl : 0 < ℓ) (x y z v : Faces p) :
    shareCov ℓ (x+z) v v ≤ Real.exp (2*(‖x-y‖/ℓ)) * shareCov ℓ (y+z) v v := by
  let r := ‖x-y‖/ℓ
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : logistic ℓ (x+z) ≤ Real.exp r * logistic ℓ (y+z) := by
    rw [logistic,logistic,←mul_div_assoc,mul_one,
      div_le_div_iff₀ (mass_pos _ _) (mass_pos _ _),one_mul]
    simpa only [norm_sub_rev y x,r] using mass_translate hl y x z
  have hs (i : Face p) : share ℓ (x+z) i ≤ Real.exp (2*r) * share ℓ (y+z) i := by
    have he : Real.exp ((x+z) i / ℓ) ≤ Real.exp r * Real.exp ((y+z) i / ℓ) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      unfold r
      rw [←add_div,div_le_div_iff_of_pos_right hl,Pi.add_apply,Pi.add_apply]
      have hd := norm_le_pi_norm (x-y) i
      rw [Pi.sub_apply,Real.norm_eq_abs] at hd
      linarith only [(abs_le.mp hd).2]
    apply (mul_le_mul he hm (logistic_bounds _ _).1.le (by positivity)).trans_eq
    rw [two_mul,Real.exp_add,share]
    ring
  let a := meanShift ℓ (y+z) v
  have hh : centeredShares ℓ (x+z) v a ≤ Real.exp (2*r)*centeredShares ℓ (y+z) v a := by
    unfold centeredShares
    rw [mul_add,Finset.mul_sum]
    apply add_le_add
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) (logistic_bounds _ _).1.le)) (sq_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
  rw [center_formula,center_formula,show a-meanShift ℓ (y+z) v = 0 from sub_self _,
    zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh
end SharpV9
