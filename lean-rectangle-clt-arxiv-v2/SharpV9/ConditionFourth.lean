import SharpV9.GaussianFourth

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

/-- Remove the component along u. The remainder can be zero. -/
theorem orthogonal_remainder (u v : Vector p) (hu : vectorNormSq u = 1)
    (hv : vectorNormSq v ≤ 1) :
    ∃ q : Vector p, faceDot q u = 0 ∧ vectorNormSq q ≤ 1 ∧
    ∀ z, (faceDot v z)^4 ≤ 8*((faceDot u z)^4+(faceDot q z)^4) := by
  let a := faceDot v u
  let q : Vector p := fun j => v j - a*u j
  have he (z) : faceDot q z = faceDot v z - a*faceDot u z := by
    simp only [q,faceDot,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  have ha : |a| ≤ 1 := by
    rw [show a = faceDot u v by simp only [a,faceDot,mul_comm]]
    exact unit_action hu hv
  have hn : vectorNormSq q = vectorNormSq v - 2*a*faceDot v u + a^2*vectorNormSq u := by
    unfold vectorNormSq faceDot
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by unfold q; ring)
  refine ⟨q,?_,?_,?_⟩
  · rw [he,show faceDot u u = 1 by simpa only [faceDot,vectorNormSq,pow_two] using hu]
    simp [a]
  · rw [hn,hu,show faceDot v u = a from rfl]
    nlinarith [sq_nonneg a]
  intro z
  have h : (a*faceDot u z)^4 ≤ (faceDot u z)^4 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (by positivity) (by
      rw [←Even.pow_abs (by decide : Even 4)]
      exact pow_le_one₀ (abs_nonneg _) ha)
  let x := a*faceDot u z
  let y := faceDot q z
  have hx : faceDot v z = x + y := by unfold x y; rw [he]; ring
  rw [hx]
  change (x+y)^4 ≤ 8*((faceDot u z)^4+y^4)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h (le_refl (y^4))) (by norm_num : (0:ℝ) ≤ 8))
  change (x+y)^4 ≤ 8*(x^4+y^4)
  linarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 6) (sq_nonneg (x+y))) (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (x-y))))]

/-- Conditional fourth-moment estimate integrated against the logistic weight.
Independence of the orthogonal remainder implements conditioning on u·G. -/
theorem conditional_fourth (u v : Vector p) (hu : vectorNormSq u = 1)
    (hv : vectorNormSq v ≤ 1) {ℓ : ℝ} (hl : 0 < ℓ) (x r : ℝ) :
    (∫ z, (faceDot v z)^4 * oneFace ℓ (x+r*faceDot u z) ∂standardGaussian p) ≤
      1664*doubleFace ℓ r x := by
  obtain ⟨q,hq,hq',hdir⟩ := orthogonal_remainder u v hu hv
  let f (s : ℝ) := oneFace ℓ (x+r*s)
  let b (z : Vector p) := f (faceDot u z)
  have hf : Continuous f := (oneFace_cont ℓ).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hc : Continuous b := hf.comp (by unfold faceDot; fun_prop : Continuous (faceDot u))
  have hb (z) : ‖b z‖ ≤ 1/ℓ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds hl _).1]
    exact (oneFace_bounds hl _).2
  have hi : Integrable b (standardGaussian p) :=
    (integrable_const (1/ℓ)).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  have him (w : Vector p) (hw : vectorNormSq w ≤ 1) :
      Integrable (fun z => (faceDot w z)^4 * b z) (standardGaussian p) := by
    simpa only [mul_comm] using (residual_fourth w hw).1.bdd_mul hc.aestronglyMeasurable ⟨1/ℓ,hb⟩
  have hmean : (∫ z, b z ∂standardGaussian p) ≤ 2*Real.exp 1*doubleFace ℓ r x := by
    change (∫ z, f (faceDot u z) ∂standardGaussian p) ≤ _
    rw [←integral_map (by unfold faceDot; fun_prop : Measurable (faceDot u)).aemeasurable
      hf.aestronglyMeasurable,Printed.standardGaussian_map_unit_faceDot u hu]
    simpa only [f,add_zero] using scalar_translate hl x r 0 (by norm_num)
  have hprod : (∫ z, (faceDot q z)^4*b z ∂standardGaussian p) =
      (∫ z, (faceDot q z)^4 ∂standardGaussian p)*(∫ z, b z ∂standardGaussian p) := by
    have h := (Printed.standardGaussian_orthogonal_faceDots_independent u q hu hq).symm.comp
      (by fun_prop : Measurable (fun s : ℝ => s^4)) hf.measurable
    exact h.integral_mul_of_integrable (residual_fourth q hq').1 hi
  apply (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (by positivity) (oneFace_bounds hl _).1)
    (((him u hu.le).add (him q hq')).const_mul 8) (ae_of_all _ fun z => ?_)).trans
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (him u hu.le) (him q hq'),hprod]
    have h1 := weighted_axis_fourth hl x r u hu
    have h2 := mul_le_mul (residual_fourth q hq').2 hmean
      (integral_nonneg (fun z => (oneFace_bounds hl _).1)) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
      (doubleFace_nn hl r x)
    unfold b f at *
    linarith only [h1,h2,h3,doubleFace_nn hl r x]
  · simp only [Pi.add_apply]
    rw [←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdir z) (oneFace_bounds hl _).1

end SharpV9
