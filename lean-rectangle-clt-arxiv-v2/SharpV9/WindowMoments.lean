import SharpV9.QuadraticWindow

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

theorem oneFace_shift_avg (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : ∀ u w : ℝ, 0 < w → ρ.real (Icc u (u+w)) ≤ K*w)
    {ℓ : ℝ} (hl : 0 < ℓ) (r : ℝ) :
    let f (x : ℝ) := ∫ z, oneFace ℓ (x+r*z) ∂gaussianReal 0 4
    Integrable f ρ ∧ (∫ x, f x ∂ρ) ≤ (4*Real.log 2)*K := by
  let ν := gaussianReal 0 4
  let F (x z : ℝ) := oneFace ℓ (x+r*z)
  have hc : Continuous (Function.uncurry F) :=
    (oneFace_cont ℓ).comp (continuous_fst.add (continuous_const.mul continuous_snd))
  have hi : Integrable (Function.uncurry F) (ρ.prod ν) := by
    apply (integrable_const (1/ℓ)).mono' hc.aestronglyMeasurable
    filter_upwards with q
    change ‖oneFace ℓ (q.1+r*q.2)‖ ≤ 1/ℓ
    rw [Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds hl _).1]
    exact (oneFace_bounds hl _).2
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ x, ∫ z, F x z ∂ν ∂ρ) ≤ _
  rw [integral_integral_swap hi]
  apply le_trans _ (show (∫ _ : ℝ, (4*Real.log 2)*K ∂ν) ≤ _ by
    rw [integral_const,measureReal_univ_eq_one,one_smul])
  apply integral_mono hi.integral_prod_right (integrable_const _)
  intro z
  simpa only [F,add_comm] using oneFace_average ρ h hl (r*z)

theorem double_cont (ℓ r : ℝ) (hl : 0 < ℓ) : Continuous (doubleFace ℓ r) := by
  unfold doubleFace
  apply continuous_of_dominated _ _ (integrable_const (1/ℓ)) _
  · intro x
    exact ((oneFace_cont ℓ).comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  · intro x
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds hl _).1]
    exact (oneFace_bounds hl _).2
  · filter_upwards with z
    exact (oneFace_cont ℓ).comp (continuous_id.add continuous_const)

theorem double_bounded {ℓ : ℝ} (hl : 0 < ℓ) (r x : ℝ) : doubleFace ℓ r x ≤ 1/ℓ := by
  have h := integral_mono_of_nonneg (μ:=gaussianReal 0 2)
    (ae_of_all _ fun z => (oneFace_bounds hl (x+r*z)).1)
    (integrable_const (1/ℓ)) (ae_of_all _ fun z => (oneFace_bounds hl _).2)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h

/-- Quadratically weighted mass of the doubled convolution under any
interval-bounded law. This uses the same second-moment weight as Step 6. -/
theorem quadratic_mass (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : ∀ u w : ℝ, 0 < w → ρ.real (Icc u (u+w)) ≤ K*w)
    {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) :
    let f := fun x => quadWeight (ℓ+r) x * doubleFace ℓ r x
    Integrable f ρ ∧ (∫ x, f x ∂ρ) ≤ 144*Real.exp 2*((4*Real.log 2)*K) := by
  intro f
  obtain ⟨hi,he⟩ := oneFace_shift_avg ρ h (by positivity : 0 < 2*ℓ) r
  let g := fun x => ∫ z, oneFace (2*ℓ) (x+r*z) ∂gaussianReal 0 4
  have hp (x) : 0 ≤ f x := mul_nonneg (quadWeight_pos _ _).le (doubleFace_nn hl r x)
  have hg (x) : f x ≤ (144*Real.exp 2)*g x := by
    have hs : 0 ≤ |x|/(2*(ℓ+r)) := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ hs 2
    norm_num at h1
    have h2 : quadWeight (ℓ+r) x ≤ 9*Real.exp (|x|/(2*(ℓ+r))) := by
      unfold quadWeight
      rw [div_pow,mul_pow,sq_abs] at h1
      rw [show x^2/(2^2*(ℓ+r)^2)/2 = (x^2/(ℓ+r)^2)/8 by field_simp; ring_nf; simp] at h1
      rw [div_pow]
      linarith only [h1,Real.one_le_exp_iff.mpr hs]
    apply (mul_le_mul_of_nonneg_right h2 (doubleFace_nn hl r x)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (doubleFace_decay hl hr x) (by norm_num : (0:ℝ) ≤ 9)).trans
    unfold g
    exact le_of_eq (by ring)
  have hc : Continuous f := (quadWeight_cont _).mul (double_cont ℓ r hl)
  have hfi : Integrable f ρ := by
    apply (hi.const_mul (144*Real.exp 2)).mono' hc.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hp x)]
    exact hg x
  refine ⟨hfi,(integral_mono hfi (hi.const_mul _) hg).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end SharpV9
