import SharpV9.ScoreFourth

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

/-- The fourth moment of any Gaussian linear form of variance at most 1.
Only a numerical bound is needed, including for a zero residual. -/
theorem residual_fourth (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    Integrable (fun z => (faceDot v z)^4) (standardGaussian p) ∧
    (∫ z, (faceDot v z)^4 ∂standardGaussian p) ≤ 24 := by
  let F (a : ℝ) (z : Vector p) := Real.exp (a * faceDot v z)
  have hi (a) : Integrable (F a) (standardGaussian p) := integrable_exp_linearProjection v a
  have hm (a) (ha : a^2 = 4) : (∫ z, F a z ∂standardGaussian p) ≤ Real.exp 2 := by
    change mgf (fun z => ∑ j, v j * z j) (standardGaussian p) a ≤ _
    rw [standardGaussian_mgf_linearProjection,ha,Real.exp_le_exp]
    change 4*vectorNormSq v/2 ≤ 2
    linarith
  have hb (z : Vector p) : (faceDot v z)^4 ≤ (3/2:ℝ) * (F 2 z + F (-2) z) := by
    let x := faceDot v z
    have h := Real.pow_div_factorial_le_exp |2*x| (abs_nonneg _) 4
    rw [Even.pow_abs (by decide : Even 4)] at h
    norm_num at h
    change x^4 ≤ (3/2:ℝ)*(Real.exp (2*x)+Real.exp (-2*x))
    rcases le_total 0 (2*x) with h1|h1
    · rw [abs_of_nonneg h1] at h
      linarith only [h,Real.exp_pos (-2*x)]
    · rw [abs_of_nonpos h1,←neg_mul] at h
      linarith only [h,Real.exp_pos (2*x)]
  have hi' := ((hi 2).add (hi (-2))).const_mul (3/2:ℝ)
  have hu : Integrable (fun z => (faceDot v z)^4) (standardGaussian p) := by
    apply hi'.mono' (show Continuous (fun z => (faceDot v z)^4) by unfold faceDot; fun_prop).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (faceDot v z)^4)]
    exact hb z
  refine ⟨hu,(integral_mono hu hi' hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi 2) (hi (-2))]
  have he : Real.exp 2 ≤ 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  linarith only [he,hm 2 (by norm_num),hm (-2) (by norm_num)]

theorem projection_pdf_fourth (s : ℝ) :
    gaussianPDFReal 0 1 s * s^4 ≤ 64*gaussianPDFReal 0 2 s := by
  have h := Real.pow_div_factorial_le_exp (s^2/4) (by positivity) 2
  norm_num at h
  have ht : Real.exp (-(s-0)^2/(2*1))*s^4 ≤ 32*Real.exp (-(s-0)^2/(2*2)) := by
    apply (mul_le_mul_of_nonneg_left (show s^4 ≤ 32*Real.exp (s^2/4) by linarith)
      (Real.exp_pos _).le).trans
    rw [mul_left_comm,←Real.exp_add,show -(s-0)^2/(2*1)+s^2/4 = -(s-0)^2/(2*2) by ring]
  have hp := Real.pi_pos
  have hs : (Real.sqrt (2*Real.pi*1))⁻¹ ≤ 2*(Real.sqrt (2*Real.pi*2))⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
                             ; linarith) (by positivity)
  simp only [gaussianPDFReal,NNReal.coe_one,NNReal.coe_ofNat]
  rw [mul_assoc]
  exact (mul_le_mul hs ht (by positivity) (by positivity)).trans_eq (by ring)

theorem weighted_axis_fourth {ℓ : ℝ} (hl : 0 < ℓ) (x r : ℝ)
    (u : Vector p) (hu : vectorNormSq u = 1) :
    (∫ z, (faceDot u z)^4 * oneFace ℓ (x+r*faceDot u z) ∂standardGaussian p) ≤
    64*doubleFace ℓ r x := by
  let F (s : ℝ) := s^4 * oneFace ℓ (x+r*s)
  have hc : Continuous F := by
    exact (continuous_id.pow 4).mul ((oneFace_cont ℓ).comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  change (∫ z, F (faceDot u z) ∂standardGaussian p) ≤ _
  rw [←integral_map (by unfold faceDot; fun_prop : Measurable (faceDot u)).aemeasurable
      hc.aestronglyMeasurable,Printed.standardGaussian_map_unit_faceDot u hu,
      integral_gaussianReal_eq_integral_smul one_ne_zero,doubleFace,
      integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0) ≠ 0),←integral_const_mul]
  simp only [smul_eq_mul,F]
  refine integral_mono_of_nonneg (ae_of_all _ fun s => mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (mul_nonneg (by positivity) (oneFace_bounds hl _).1)) ((scalar_pdf_int hl _ _ _ _).const_mul 64) ?_
  filter_upwards with s
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (projection_pdf_fourth s) (oneFace_bounds hl _).1

end SharpV9
