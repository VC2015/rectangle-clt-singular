import SharpV9.Spatial
import SharpV9.RegBound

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

/-- Scalar logistic density, represented using two equal faces. -/
def oneFace (ℓ x : ℝ) := rateSum ℓ (duplicate (x-ℓ*Real.log 2))

theorem oneFace_cont (ℓ : ℝ) : Continuous (oneFace ℓ) :=
  (rate_continuous ℓ).comp (duplicate_continuous.comp (continuous_id.sub continuous_const))

theorem oneFace_bounds {ℓ : ℝ} (hl : 0 < ℓ) (x : ℝ) :
    0 ≤ oneFace ℓ x ∧ oneFace ℓ x ≤ 1/ℓ := rate_bounds hl _

/-- The convolution b_(2t) with r = sqrt t. -/
def doubleFace (ℓ r x : ℝ) :=
  ∫ z, oneFace ℓ (x+r*z) ∂gaussianReal 0 2

theorem doubleFace_nn {ℓ : ℝ} (hl : 0 < ℓ) (r x : ℝ) : 0 ≤ doubleFace ℓ r x :=
  integral_nonneg fun _ => (oneFace_bounds hl _).1

theorem scalar_pdf_int {ℓ : ℝ} (hl : 0 < ℓ) (x r a : ℝ) (b : ℝ≥0) :
    Integrable (fun z => gaussianPDFReal a b z * oneFace ℓ (x+r*z)) volume := by
  have hm := ((oneFace_cont ℓ).comp (continuous_const.add (continuous_const.mul continuous_id :
    Continuous (fun z : ℝ => r*z))) : Continuous (fun z => oneFace ℓ (x+r*z)))
  suffices hi : Integrable (fun z => oneFace ℓ (x+r*z) * gaussianPDFReal a b z) volume by
    simpa only [mul_comm] using hi
  apply (integrable_gaussianPDFReal a b).bdd_mul hm.aestronglyMeasurable
  refine ⟨1/ℓ,fun z => ?_⟩
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds hl _).1]
  exact (oneFace_bounds hl _).2

theorem pdf_double (d z : ℝ) (hd : |d| ≤ 1) :
    gaussianPDFReal d 1 z ≤ (2*Real.exp 1)*gaussianPDFReal 0 2 z := by
  have he : Real.exp (-(z-d)^2/(2*1)) ≤ Real.exp 1 * Real.exp (-(z-0)^2/(2*2)) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (z-2*d),sq_le_sq.mpr (show |d| ≤ |(1:ℝ)| by simpa using hd)]
  have hp := Real.pi_pos
  have hs : (Real.sqrt (2*Real.pi*1))⁻¹ ≤ 2*(Real.sqrt (2*Real.pi*2))⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
                             ; linarith) (by positivity)
  simp only [gaussianPDFReal,NNReal.coe_one,NNReal.coe_ofNat]
  exact (mul_le_mul hs he (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

theorem scalar_translate {ℓ : ℝ} (hl : 0 < ℓ) (x r d : ℝ) (hd : |d| ≤ 1) :
    (∫ z, oneFace ℓ (x+r*(z+d)) ∂gaussianReal 0 1) ≤
      (2*Real.exp 1)*doubleFace ℓ r x := by
  have hc : Continuous (fun z => oneFace ℓ (x+r*z)) :=
    (oneFace_cont ℓ).comp (continuous_const.add (continuous_const.mul continuous_id))
  rw [← integral_map (show Measurable (fun z : ℝ => z+d) from measurable_id.add_const d).aemeasurable hc.aestronglyMeasurable,
      gaussianReal_map_add_const,zero_add,doubleFace,
      integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0) ≠ 0),←integral_const_mul]
  simp only [smul_eq_mul]
  apply integral_mono (scalar_pdf_int hl _ _ _ _) ((scalar_pdf_int hl _ _ _ _).const_mul _)
  intro z
  exact (mul_le_mul_of_nonneg_right (pdf_double d z hd) (oneFace_bounds hl _).1).trans_eq
    (by simp only [Pi.mul_apply]; ring)

theorem projected_law (u : Vector p) (hu : vectorNormSq u = 1) (k : Fin p) :
    (standardGaussian p).map (faceDot u) = gaussianReal 0 1 := by
  let R : Matrix (Fin p) (Fin p) ℝ := fun _ => u
  have hr : (R * R.transpose) k k = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,R,vectorNormSq,pow_two] using hu
  rw [←gaussianLaw_map_eval_eq_standard R k hr, gaussianLaw,
    Measure.map_map (measurable_pi_apply k) (measurable_mulVec R)]
  rfl

theorem unit_action {u v : Vector p} (hu : vectorNormSq u = 1)
    (hv : vectorNormSq v ≤ 1) : |faceDot u v| ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  change (faceDot u v)^2 ≤ vectorNormSq u * vectorNormSq v at h
  rw [hu,one_mul] at h
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact h.trans hv) zero_le_one

theorem translate_face (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p)
    (v : Vector p) (hv : vectorNormSq v ≤ 1) :
    faceDensity ℓ (noise A t) (scoreNoise A t y v) i ≤
      (2*Real.exp 1)*doubleFace ℓ (Real.sqrt t) (y i) := by
  let u := factor A i
  have hu := factor_unit A hA i
  have hc : Continuous (fun z => oneFace ℓ (y i+Real.sqrt t*(z+faceDot u v))) :=
    (oneFace_cont ℓ).comp (continuous_const.add (continuous_const.mul
      (continuous_id.add continuous_const)))
  have he := scalar_translate hl (y i) (Real.sqrt t) _ (unit_action hu hv)
  rw [←projected_law u hu i.1,integral_map (by unfold faceDot; fun_prop :
    Measurable (faceDot u)).aemeasurable hc.aestronglyMeasurable] at he
  apply le_trans _ he
  rw [←gaussWeight_integral]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => (weight_bounds hl _ i).1.le)
    ((integrable_const (1/ℓ)).mono' (hc.comp (by unfold faceDot; fun_prop :
      Continuous (faceDot u))).aestronglyMeasurable (ae_of_all _ fun z => ?_)) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds hl _).1]
    exact (oneFace_bounds hl _).2
  · filter_upwards with z
    apply (weight_le_duplicate hl (scoreNoise A t (scoreNoise A t y v) z) i).trans
    change oneFace ℓ (y i + Real.sqrt t*faceDot u v + Real.sqrt t*faceDot u z) ≤
      oneFace ℓ (y i+Real.sqrt t*(faceDot u z+faceDot u v))
    exact le_of_eq (by congr 1; ring)

end SharpV9
