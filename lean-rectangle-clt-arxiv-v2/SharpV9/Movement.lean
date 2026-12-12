import SharpV9.Actual

/-! Instead of differentiating the perturbed test in λ at an endpoint,
we compare its two logistic values by two parallel translates.
This works for any bounded continuous displacement, even when the
displacement depends on the scores. -/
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

open FaceSmoother

def test (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p) :=
  -(∫ z, logistic ℓ (x+z) ∂ν)

theorem squeeze_logistic {ℓ : ℝ} (hl : 0 < ℓ) {a : ℝ} (x z d : Faces p)
    (hd : ‖d‖ ≤ a) :
    logistic ℓ (x-d+z) ∈ Icc
      ((exponentialRectangleLaw p).real {e | (x,e) ∈ lowerEvent ℓ z (-a)})
      ((exponentialRectangleLaw p).real {e | (x,e) ∈ lowerEvent ℓ z a}) := by
  have he : logistic ℓ (x-d+z) =
      (exponentialRectangleLaw p).real {e | (x-d,e) ∈ lowerEvent ℓ z 0} := by
    rw [←shift_probability_faces hl, ←model_F hl]
    simp [shiftOffsets]
  rw [he]
  have hb (i) : |d i| ≤ a := by rw [←Real.norm_eq_abs]; exact (norm_le_pi_norm d i).trans hd
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro e he i
    have h := he i
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h,(abs_le.mp (hb i)).1]
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro e he i
    have h := he i
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h,(abs_le.mp (hb i)).2]

theorem logistic_integrable {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (ℓ : ℝ)
    {g : X → Faces p} (hg : Measurable g) :
    Integrable (fun y => logistic ℓ (g y)) ρ := by
  refine (integrable_const (1:ℝ)).mono'
    ((logistic_continuous ℓ).measurable.comp hg).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖logistic ℓ (g y)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (logistic_bounds ℓ _).1]
  exact (logistic_bounds ℓ _).2

theorem move_logistic (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (hK : WindowBound ρ K) {ℓ a : ℝ} (hl : 0 < ℓ) (ha : 0 < a)
    {f : Faces p → Faces p} (hf : Continuous f) (hbd : ∀ y, ‖f y‖ ≤ a)
    (z : Faces p) :
    |(∫ y, logistic ℓ (y-f y+z) ∂ρ) - ∫ y, logistic ℓ (y+z) ∂ρ| ≤ K*(2*a) := by
  let ν := exponentialRectangleLaw p
  let P (u : ℝ) (y : Faces p) := ν.real {e | (y,e) ∈ lowerEvent ℓ z u}
  have hi (u) : Integrable (P u) ρ := section_integrable ρ ν (lower_measurable _ _ _)
  have h0 := logistic_integrable ρ ℓ (g:=fun y => y+z) (measurable_id.add measurable_const)
  have h1 := logistic_integrable ρ ℓ (g:=fun y => y-f y+z)
    ((measurable_id.sub hf.measurable).add measurable_const)
  have he (y : Faces p) : logistic ℓ (y+z) ∈ Icc (P (-a) y) (P a y) := by
    simpa only [sub_zero] using squeeze_logistic hl y z 0 (by simpa using ha.le : ‖(0:Faces p)‖ ≤ a)
  have hd (y : Faces p) := squeeze_logistic hl y z (f y) (hbd y)
  have hb := lower_difference ρ hK ℓ z ha
  rw [section_integral _ _ (lower_measurable _ _ _),
    section_integral _ _ (lower_measurable _ _ _)] at hb
  change (∫ y, P a y ∂ρ) - (∫ y, P (-a) y ∂ρ) ≤ K*(2*a) at hb
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_sub (integral_mono h1 (hi a) (fun y => (hd y).2))
    (integral_mono (hi (-a)) h0 (fun y => (he y).1))).trans hb,
    (sub_le_sub (integral_mono h0 (hi a) (fun y => (he y).2))
    (integral_mono (hi (-a)) h1 (fun y => (hd y).1))).trans hb⟩

theorem move_test (ρ ν : Measure (Faces p)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {K : ℝ} (hK : WindowBound ρ K) {ℓ a : ℝ} (hl : 0 < ℓ) (ha : 0 < a)
    {f : Faces p → Faces p} (hf : Continuous f) (hbd : ∀ y, ‖f y‖ ≤ a) :
    |(∫ y, test ℓ ν (y-f y) ∂ρ) - ∫ y, test ℓ ν y ∂ρ| ≤ K*(2*a) := by
  have h0 := logistic_integrable (ρ.prod ν) ℓ
    (g:=fun r => r.1+r.2) (measurable_fst.add measurable_snd)
  have h1 := logistic_integrable (ρ.prod ν) ℓ
    (g:=fun r => r.1-f r.1+r.2) ((measurable_fst.sub (hf.measurable.comp measurable_fst)).add measurable_snd)
  simp only [test,integral_neg]
  rw [←integral_prod _ h1,←integral_prod _ h0,integral_prod_symm _ h1,integral_prod_symm _ h0,
    neg_sub_neg, abs_sub_comm,←integral_sub h1.integral_prod_right h0.integral_prod_right]
  apply (abs_integral_le_integral_abs).trans
  have he := integral_mono (h1.integral_prod_right.sub h0.integral_prod_right).abs
    (integrable_const (K*(2*a))) (fun z => move_logistic ρ hK hl ha hf hbd z)
  simpa only [Pi.sub_apply,integral_const,measureReal_univ_eq_one,one_smul] using he
end SharpV9
