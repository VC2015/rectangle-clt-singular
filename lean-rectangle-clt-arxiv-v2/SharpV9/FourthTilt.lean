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

/-- Translate the Gaussian by an arbitrary direction. -/
theorem linear_tilt (g : Vector p → ℝ) (d : Vector p) :
    (∫ z, Real.exp (faceDot d z)*g z ∂standardGaussian p) =
      Real.exp (vectorNormSq d/2) * ∫ z, g (z+d) ∂standardGaussian p := by
  rw [standardGaussian_integral_density_mul,standardGaussian_integral_density_mul,
    ←integral_const_mul,←integral_add_right_eq_self
      (fun z : Vector p => standardGaussianDensity p z * (Real.exp (faceDot d z)*g z)) d]
  apply integral_congr_ae
  filter_upwards with z
  have hf : faceDot d (z+d) = faceDot d z + vectorNormSq d := by
    simp only [faceDot,Pi.add_apply,mul_add,Finset.sum_add_distrib,vectorNormSq,pow_two]
  rw [standardGaussianDensity_translate,hf]
  have he : Real.exp (-faceDot d z-vectorNormSq d/2) *
      Real.exp (faceDot d z+vectorNormSq d) = Real.exp (vectorNormSq d/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [←he]
  ring

theorem exp_projected_face (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p)
    (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    let f := fun z => Real.exp (faceDot v z)*gaussWeight A t ℓ y i z
    Integrable f (standardGaussian p) ∧
    (∫ z, f z ∂standardGaussian p) ≤ (2*Real.exp 2)*doubleFace ℓ (Real.sqrt t) (y i) := by
  intro f
  have h : (∫ z, f z ∂standardGaussian p) =
      Real.exp (vectorNormSq v/2) * faceDensity ℓ (noise A t) (scoreNoise A t y v) i := by
    unfold f
    rw [linear_tilt,←gaussWeight_integral]
    simp only [gaussWeight,scoreNoise_add]
  constructor
  · exact Integrable.of_integral_ne_zero (h.symm.trans_gt
      (mul_pos (Real.exp_pos _) (density_strict _ hl _ _))).ne'
  · rw [h]
    apply (mul_le_mul (Real.exp_le_exp.mpr (show vectorNormSq v/2 ≤ 1 by linarith))
      (translate_face A hA t hl y i v hv) (density_strict _ hl _ _).le (Real.exp_pos _).le).trans
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    ring_nf
    exact le_rfl

theorem moment_tangent (b x : ℝ) :
    4*b^3*x-3*b^4 ≤ 24*(Real.exp x+Real.exp (-x)) := by
  apply le_trans (b:=x^4)
  · linarith only [mul_nonneg (sq_nonneg (x-b)) (add_nonneg (sq_nonneg (x+b))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg b)))]
  have hh := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 4
  norm_num [Nat.factorial] at hh
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hh
    linarith only [hh, Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at hh
    linarith only [hh,Real.exp_pos x]

theorem projected_stein (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p) (v : Vector p) :
    let g := gaussWeight A t ℓ y i
    let R := faceHessian ℓ (noise A t) y * factor A
    Integrable (fun z => faceDot v z * g z) (standardGaussian p) ∧
      (∫ z, faceDot v z * g z ∂standardGaussian p) = Real.sqrt t * faceDot (R i) v := by
  intro g R
  have hm : Measurable g := ((weight_continuous ℓ i).comp (scoreNoise_cont A t y)).measurable
  have hb (z) : ‖g z‖ ≤ 1/ℓ := by
    rw [Real.norm_eq_abs]
    exact (abs_of_pos (weight_bounds hl (scoreNoise A t y z) i).1).le.trans
      (weight_bounds hl _ _).2
  have hj (j : Fin p) : Integrable (fun z => z j * g z) (standardGaussian p) := by
    simpa only [mul_comm] using (standardGaussian_integrable_coordinate p j).bdd_mul
      hm.aestronglyMeasurable ⟨1/ℓ,hb⟩
  have he (z) : faceDot v z * g z = ∑ j, v j * (z j * g z) := by
    simp only [faceDot,Finset.sum_mul,mul_assoc]
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => (hj j).const_mul _),?_⟩
  rw [integral_finset_sum _ (fun j _ => (hj j).const_mul (v j)),faceDot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,show (∫ z, z j*g z ∂standardGaussian p) = Real.sqrt t * R i j from
    gaussWeight_stein A t hl y i j]
  ring

theorem tilted_fourth (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p)
    (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    let w := faceDensity ℓ (noise A t) y i
    let R := faceHessian ℓ (noise A t) y * factor A
    w * (Real.sqrt t * faceDot (R i) v / w)^4 ≤
      96*Real.exp 2*doubleFace ℓ (Real.sqrt t) (y i) := by
  intro w R
  let g := gaussWeight A t ℓ y i
  let b := Real.sqrt t * faceDot (R i) v / w
  obtain ⟨hi,he⟩ := projected_stein A t hl y i v
  obtain ⟨hp,hep⟩ := exp_projected_face A hA t hl y i v hv
  obtain ⟨hn,hen⟩ := exp_projected_face A hA t hl y i (-v)
    (by simpa only [vectorNormSq,Pi.neg_apply,neg_sq] using hv)
  have hw : 0 < w := density_strict _ hl _ _
  have hg : (∫ z, g z ∂standardGaussian p) = w := gaussWeight_integral A t ℓ y i
  have hi' := Integrable.of_integral_ne_zero (hg.symm.trans_gt hw).ne'
  have h := integral_mono ((hi.const_mul (4*b^3)).sub (hi'.const_mul (3*b^4)))
    ((hp.add hn).const_mul 24) (fun z => by
      have hv' : faceDot (-v) z = -faceDot v z := by
        simp only [faceDot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
      change 4*b^3*(faceDot v z*g z) - 3*b^4*g z ≤
        24*(Real.exp (faceDot v z)*g z + Real.exp (faceDot (-v) z)*g z)
      rw [hv']
      linarith only [mul_le_mul_of_nonneg_right (moment_tangent b (faceDot v z))
        (show 0 ≤ g z from (weight_bounds hl _ _).1.le)])
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (hi.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add hp hn,he,hg] at h
  have heq : 4*b^3*(Real.sqrt t * faceDot (R i) v) - 3*b^4*w = w*b^4 := by
    rw [show Real.sqrt t * faceDot (R i) v = b*w from (div_mul_cancel₀ _ hw.ne').symm]
    ring
  apply le_trans heq.ge
  apply h.trans
  linarith only [hep,hen]

end SharpV9
