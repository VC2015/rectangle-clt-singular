import SharpV9.FaceMarginal

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

/-- A scalar logistic kernel is comparable to a two-sided exponential. -/
theorem oneFace_shape {ℓ : ℝ} (hl : 0 < ℓ) (x : ℝ) :
    let d := Real.exp (-|x|/ℓ)
    ℓ*oneFace ℓ x = d/(1+d)^2 := by
  intro d
  rw [oneFace,rateSum,duplicate_logistic hl,mul_div_cancel₀ _ hl.ne']
  have hp := Real.exp_pos (x/ℓ)
  unfold d
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,neg_div,Real.exp_neg]
    field_simp
    ring
  · rw [abs_of_nonpos h,neg_neg]
    field_simp
    ring

theorem oneFace_exp {ℓ : ℝ} (hl : 0 < ℓ) (x : ℝ) :
    ℓ*oneFace ℓ x ≤ Real.exp (-|x|/ℓ) ∧
    Real.exp (-|x|/ℓ) ≤ 4*ℓ*oneFace ℓ x := by
  rw [mul_assoc,oneFace_shape hl]
  let d := Real.exp (-|x|/ℓ)
  have hp : 0 < d := Real.exp_pos _
  have hd : d ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg x)) hl.le)
  change d/(1+d)^2 ≤ d ∧ d ≤ 4*(d/(1+d)^2)
  rw [div_le_iff₀ (by positivity),←mul_div_assoc,le_div_iff₀ (by positivity)]
  constructor
  · exact le_mul_of_one_le_right hp.le (one_le_pow₀ (by linarith))
  · rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hp.le

theorem product_logistic {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) (x z : ℝ) :
    Real.exp (|x|/(2*(ℓ+r))) * oneFace ℓ (x+r*z) ≤
      Real.exp |z| * (8*oneFace (2*ℓ) (x+r*z)) := by
  have he : |x|/(2*(ℓ+r)) + -|x+r*z|/ℓ ≤ |z| + -|x+r*z|/(2*ℓ) := by
    have h := abs_sub (x+r*z) (r*z)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hr] at h
    have hh : |x|/(2*(ℓ+r)) ≤ |x+r*z|/(2*ℓ) + |z| := by
      apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*(ℓ+r))).trans
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))
        ((div_le_iff₀ (by positivity)).mpr (by nlinarith [abs_nonneg z]))
    apply le_trans (add_le_add hh le_rfl)
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ hl
  rw [mul_left_comm,mul_left_comm ℓ (Real.exp |z|)]
  apply (mul_le_mul_of_nonneg_left (oneFace_exp hl _).1 (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  apply (Real.exp_le_exp.mpr he).trans
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((oneFace_exp (by positivity : 0 < 2*ℓ) _).2.trans_eq
    (by ring)) (Real.exp_pos _).le

theorem product_normal (z : ℝ) :
    Real.exp |z| *gaussianPDFReal 0 2 z ≤ 2*Real.exp 2*gaussianPDFReal 0 4 z := by
  have hp := Real.pi_pos
  have hs : (Real.sqrt (2*Real.pi*2))⁻¹ ≤ 2*(Real.sqrt (2*Real.pi*4))⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
                             ; linarith) (by positivity)
  have he : Real.exp |z| *Real.exp (-(z-0)^2/(2*2)) ≤ Real.exp 2*Real.exp (-(z-0)^2/(2*4)) := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (|z|-4),sq_abs z]
  simp only [gaussianPDFReal,NNReal.coe_ofNat]
  rw [mul_left_comm]
  exact (mul_le_mul hs he (by positivity) (by positivity)).trans_eq (by ring)

theorem doubleFace_decay {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) (x : ℝ) :
    Real.exp (|x|/(2*(ℓ+r))) * doubleFace ℓ r x ≤
      (16*Real.exp 2) * ∫ z, oneFace (2*ℓ) (x+r*z) ∂gaussianReal 0 4 := by
  rw [doubleFace,integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (4:ℝ≥0) ≠ 0),
    ←integral_const_mul,←integral_const_mul]
  simp only [smul_eq_mul]
  apply integral_mono ((scalar_pdf_int hl _ _ _ _).const_mul _)
    ((scalar_pdf_int (by positivity : 0 < 2*ℓ) _ _ _ _).const_mul _)
  intro z
  have hi := mul_le_mul_of_nonneg_left (product_logistic hl hr x z) (gaussianPDFReal_nonneg 0 2 z)
  have hj := mul_le_mul_of_nonneg_right (product_normal z)
    (oneFace_bounds (by positivity : 0 < 2*ℓ) (x+r*z)).1
  linarith only [hi,hj]

end SharpV9
