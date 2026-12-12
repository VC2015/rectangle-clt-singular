import SharpV9.ConditionFourth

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

/-- Weighted Jensen inequality for the projected score, with the weight
left unnormalized. The supporting line is taken at its weighted mean. -/
theorem jensen_projection (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p)
    (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    let w := faceDensity ℓ (noise A t) y i
    let R := faceHessian ℓ (noise A t) y * factor A
    w * (Real.sqrt t * faceDot (R i) v / w)^4 ≤
      ∫ z, (faceDot v z)^4 * gaussWeight A t ℓ y i z ∂standardGaussian p := by
  intro w R
  let g := gaussWeight A t ℓ y i
  let b := Real.sqrt t * faceDot (R i) v / w
  obtain ⟨hi,he⟩ := projected_stein A t hl y i v
  have hw : 0 < w := density_strict _ hl _ _
  have hg : (∫ z, g z ∂standardGaussian p) = w := gaussWeight_integral A t ℓ y i
  have hi' := Integrable.of_integral_ne_zero (hg.symm.trans_gt hw).ne'
  have hm : Measurable g := ((weight_continuous ℓ i).comp (scoreNoise_cont A t y)).measurable
  have hb (z) : ‖g z‖ ≤ 1/ℓ := by
    rw [Real.norm_eq_abs]
    exact (abs_of_pos (weight_bounds hl (scoreNoise A t y z) i).1).le.trans (weight_bounds hl _ _).2
  have hi4 : Integrable (fun z => (faceDot v z)^4 * g z) (standardGaussian p) := by
    simpa only [mul_comm] using (residual_fourth v hv).1.bdd_mul hm.aestronglyMeasurable ⟨1/ℓ,hb⟩
  have h := integral_mono ((hi.const_mul (4*b^3)).sub (hi'.const_mul (3*b^4))) hi4
    (fun z => by
      let x := faceDot v z
      have ht : 4*b^3*x-3*b^4 ≤ x^4 := by
        linarith only [mul_nonneg (sq_nonneg (x-b)) (add_nonneg (sq_nonneg (x+b))
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg b)))]
      change 4*b^3*(x*g z)-3*b^4*g z ≤ x^4*g z
      rw [←mul_assoc,←sub_mul]
      exact mul_le_mul_of_nonneg_right ht (weight_bounds hl _ _).1.le)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul,he,hg] at h
  have heq : 4*b^3*(Real.sqrt t * faceDot (R i) v) - 3*b^4*w = w*b^4 := by
    rw [show Real.sqrt t * faceDot (R i) v = b*w from (div_mul_cancel₀ _ hw.ne').symm]
    ring
  exact heq.ge.trans h

theorem projected_score_bound (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p)
    (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    let w := faceDensity ℓ (noise A t) y i
    let R := faceHessian ℓ (noise A t) y * factor A
    w * (Real.sqrt t * faceDot (R i) v / w)^4 ≤
      1664*doubleFace ℓ (Real.sqrt t) (y i) := by
  intro w R
  let u := factor A i
  let f (z : Vector p) := oneFace ℓ (y i+Real.sqrt t*faceDot u z)
  have hc : Continuous f :=
    (oneFace_cont ℓ).comp (continuous_const.add (continuous_const.mul
      (by unfold faceDot; fun_prop : Continuous (faceDot u))))
  have hi : Integrable (fun z => (faceDot v z)^4*f z) (standardGaussian p) := by
    have hb (z) : ‖f z‖ ≤ 1/ℓ := by
      rw [Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds hl _).1]
      exact (oneFace_bounds hl _).2
    simpa only [mul_comm] using (residual_fourth v hv).1.bdd_mul hc.aestronglyMeasurable ⟨1/ℓ,hb⟩
  apply (jensen_projection A t hl y i v hv).trans
  refine le_trans ?_ (conditional_fourth u v (factor_unit A hA i) hv hl (y i) (Real.sqrt t))
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (by positivity)
    (weight_bounds hl _ _).1.le) hi ?_
  filter_upwards with z
  exact mul_le_mul_of_nonneg_left (weight_le_duplicate hl (scoreNoise A t y z) i) (by positivity)


theorem scale_conditional {w x d r ℓ : ℝ} (hw : 0 < w) (hl : 0 < ℓ) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (h0 : w ≤ 2*Real.exp 1*d) (h1 : |ℓ*x/w| ≤ 3)
    (h2 : w*(r*x/w)^4 ≤ 1664*d) :
    w*((ℓ+r)*x/w)^4 ≤ (64*Real.exp 1)^2*d := by
  have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have ha : |(ℓ+r)*x/w| ≤ 2*|max ℓ r*x/w| := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < ℓ+r),abs_div,abs_mul,
        abs_of_pos (by positivity : 0 < max ℓ r),←mul_div_assoc,←mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left ℓ r,le_max_right ℓ r]) (abs_nonneg _)) (abs_nonneg _)
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 4
  rw [mul_pow,show |(ℓ+r)*x/w|^4 = ((ℓ+r)*x/w)^4 from Even.pow_abs (by decide) _,
      show |max ℓ r*x/w|^4 = (max ℓ r*x/w)^4 from Even.pow_abs (by decide) _] at hb
  apply (mul_le_mul_of_nonneg_left hb hw.le).trans
  have heq : (64*Real.exp 1)^2 = 4096*Real.exp 2 := by
    rw [mul_pow,sq (Real.exp 1),←Real.exp_add]; norm_num
  rw [heq]
  rcases le_total r ℓ with h|h
  · rw [max_eq_left h]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 4
    rw [Even.pow_abs (by decide : Even 4)] at h3
    linarith only [mul_le_mul_of_nonneg_left h3 hw.le,h0,mul_le_mul_of_nonneg_right he hd,
      mul_nonneg (Real.exp_pos 2).le hd]
  · rw [max_eq_right h]
    have hmin : (7:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    linarith only [h2,mul_le_mul_of_nonneg_right hmin hd,hd]

/-- The V11 fourth moment, with the scale on the left. The Euclidean norm is
taken after applying the full Gaussian factor, with no dimension loss. -/
theorem score_fourth_conditional (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p) :
    let w := faceDensity ℓ (noise A t) y i
    let R := faceHessian ℓ (noise A t) y * factor A
    w*((ℓ+Real.sqrt t)*Real.sqrt (vectorNormSq (R i))/w)^4 ≤
      (64*Real.exp 1)^2*doubleFace ℓ (Real.sqrt t) (y i) := by
  intro w R
  obtain ⟨v,hv,he⟩ := norming_direction (R i)
  have h0 := translate_face A hA t hl y i 0
    (by simp [vectorNormSq])
  simp only [scoreNoise,Matrix.mulVec_zero,smul_zero,add_zero] at h0
  rw [←he]
  exact scale_conditional (density_strict _ hl _ _) hl (Real.sqrt_nonneg _)
    (doubleFace_nn hl _ _) h0 (small_score A hA t hl y i v hv)
    (projected_score_bound A hA t hl y i v hv)

end SharpV9
