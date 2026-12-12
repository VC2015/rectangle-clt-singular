import SharpV9.FourthTilt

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

theorem norming_direction (x : Vector p) :
    ∃ v : Vector p, vectorNormSq v ≤ 1 ∧ faceDot x v = Real.sqrt (vectorNormSq x) := by
  have hn : 0 ≤ vectorNormSq x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let a := Real.sqrt (vectorNormSq x)
  have hs : a^2 = vectorNormSq x := Real.sq_sqrt hn
  refine ⟨fun j => x j/a,?_,?_⟩
  · simp only [vectorNormSq,div_pow,←Finset.sum_div]
    change vectorNormSq x / a^2 ≤ 1
    rw [←hs]
    exact div_self_le_one _
  · simp only [faceDot,←mul_div_assoc,←sq,←Finset.sum_div]
    change vectorNormSq x / a = a
    by_cases h : a = 0
    · rw [←hs,h]; norm_num
    rw [←hs,sq,mul_div_cancel_right₀ _ h]

theorem small_score (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p)
    (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    let w := faceDensity ℓ (noise A t) y i
    let R := faceHessian ℓ (noise A t) y * factor A
    |ℓ * faceDot (R i) v / w| ≤ 3 := by
  intro w R
  have hw : 0 < w := density_strict _ hl _ _
  have he : faceDot (R i) v = (faceHessian ℓ (noise A t) y *ᵥ (factor A *ᵥ v)) i := by
    rw [Matrix.mulVec_mulVec]
    rfl
  have hn : ‖factor A *ᵥ v‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
      rw [Real.norm_eq_abs]
      exact unit_action (factor_unit A hA k) hv
  rw [abs_div,abs_mul,abs_of_pos hw,abs_of_pos hl,he,div_le_iff₀ hw]
  apply (mul_le_mul_of_nonneg_left (hessian_bound _ hl _ _ _) hl.le).trans
  change ℓ*(w*(3*‖factor A *ᵥ v‖/ℓ)) ≤ _
  rw [mul_left_comm,mul_div_cancel₀ _ hl.ne',mul_comm 3 w]
  exact mul_le_mul_of_nonneg_left (by linarith) hw.le

theorem scale_fourth {w x d r ℓ : ℝ} (hw : 0 < w) (hl : 0 < ℓ) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (h0 : w ≤ 2*Real.exp 1*d) (h1 : |ℓ*x/w| ≤ 3)
    (h2 : w*(r*x/w)^4 ≤ 96*Real.exp 2*d) :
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
    linarith only [h2,mul_nonneg (Real.exp_pos 2).le hd]

/-- The V10 fourth moment, with the scale on the left. The Euclidean norm is
taken after applying the full Gaussian factor, with no dimension loss. -/
theorem face_score_fourth (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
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
  exact scale_fourth (density_strict _ hl _ _) hl (Real.sqrt_nonneg _)
    (doubleFace_nn hl _ _) h0 (small_score A hA t hl y i v hv)
    (tilted_fourth A hA t hl y i v hv)

end SharpV9
