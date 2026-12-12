import SharpV9.Ratio
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Directional derivatives act on the 2p scores independently.
Taking the Gaussian average can therefore be done after differentiating.
The denominators below are strictly positive for every face. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}


def share (ℓ : ℝ) (x : Faces p) (i : Face p) := Real.exp (x i/ℓ) * logistic ℓ x

def meanShift (ℓ : ℝ) (x v : Faces p) := ∑ i, share ℓ x i * v i

def weightAction (ℓ : ℝ) (x v : Faces p) (i : Face p) :=
  weight ℓ x i * (v i - 2 * meanShift ℓ x v) / ℓ

theorem share_total (ℓ : ℝ) (x : Faces p) : ∑ i, share ℓ x i = 1-logistic ℓ x := by
  have hp := (mass_pos ℓ x).ne'
  have he : ∑ i, Real.exp (x i/ℓ) = mass ℓ x - 1 := by simp [mass]
  simp only [share, ← Finset.sum_mul,he,logistic]
  field_simp

theorem meanShift_bound (ℓ : ℝ) (x v : Faces p) : |meanShift ℓ x v| ≤ ‖v‖ := by
  have h := logistic_bounds ℓ x
  have he (i : Face p) : 0 ≤ share ℓ x i :=
    mul_nonneg (Real.exp_pos _).le h.1.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i, share ℓ x i * ‖v‖)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (he i),←Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (he i)
  rw [←Finset.sum_mul,share_total]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.1])

theorem weightAction_bound {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) (i : Face p) :
    |weightAction ℓ x v i| ≤ weight ℓ x i * (3*‖v‖/ℓ) := by
  rw [weightAction,abs_div,abs_of_pos hl,abs_mul,abs_of_pos (weight_bounds hl _ _).1,
    ←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  apply mul_le_mul_of_nonneg_left _ (weight_bounds hl _ _).1.le
  have hv := norm_le_pi_norm v i
  rw [Real.norm_eq_abs] at hv
  have he := abs_sub (v i) (2*meanShift ℓ x v)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [he,hv,meanShift_bound ℓ x v]

theorem mass_deriv {x : ℝ → Faces p} {t : ℝ} {v : Faces p}
    (hd : ∀ i, HasDerivAt (fun u => x u i) (v i) t) (ℓ : ℝ) :
    HasDerivAt (fun u => mass ℓ (x u))
      (∑ i, Real.exp (x t i/ℓ)*(v i/ℓ)) t := by
  unfold mass
  apply HasDerivAt.const_add
  apply HasDerivAt.sum
  exact fun i _ => ((hd i).div_const ℓ).exp

theorem logistic_deriv {x : ℝ → Faces p} {t : ℝ} {v : Faces p}
    (hd : ∀ i, HasDerivAt (fun u => x u i) (v i) t) (ℓ : ℝ) :
    HasDerivAt (fun u => logistic ℓ (x u)) (-(∑ i, weight ℓ (x t) i * v i)) t := by
  have h := (mass_deriv hd ℓ).inv (mass_pos ℓ (x t)).ne'
  simp only [logistic,one_div]
  convert h using 1
  rw [neg_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold weight logistic
  ring

theorem logistic_deriv_mean {x : ℝ → Faces p} {t : ℝ} {v : Faces p}
    (hd : ∀ i, HasDerivAt (fun u => x u i) (v i) t) (ℓ : ℝ) :
    HasDerivAt (fun u => logistic ℓ (x u))
      (-(logistic ℓ (x t) * meanShift ℓ (x t) v / ℓ)) t := by
  convert logistic_deriv hd ℓ using 1
  unfold meanShift
  rw [Finset.mul_sum,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold share weight
  ring

theorem weight_deriv {x : ℝ → Faces p} {t : ℝ} {v : Faces p}
    (hd : ∀ i, HasDerivAt (fun u => x u i) (v i) t) (ℓ : ℝ) (i : Face p) :
    HasDerivAt (fun u => weight ℓ (x u) i) (weightAction ℓ (x t) v i) t := by
  convert ((((hd i).div_const ℓ).exp.mul ((logistic_deriv_mean hd ℓ).pow 2)).div_const ℓ)
    using 1
  unfold weightAction weight
  ring
end SharpV9
