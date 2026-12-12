import SharpV9.Remainder

/-! The endpoint comparison on the law of the perturbed scores.
The inverse displacement is explicit from the fixed point identity. -/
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


theorem test_measurable (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (ℓ : ℝ) :
    Measurable (test ℓ ν) := by
  have h := (logistic_continuous (p:=p) ℓ).measurable.comp
    (show Measurable (fun z : Faces p × Faces p => z.1+z.2) from measurable_fst.add measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable.neg

theorem test_integrable {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (ℓ : ℝ) {g : X → Faces p}
    (hg : Measurable g) : Integrable (fun x => test ℓ ν (g x)) ρ := by
  have hi := logistic_integrable (ρ.prod ν) ℓ (g:=fun z => g z.1+z.2)
    ((hg.comp measurable_fst).add measurable_snd)
  exact hi.integral_prod_left.neg

theorem correction_expectation (ρ ν : Measure (Faces p)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {K : ℝ} (hK : WindowBound ρ K)
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (l : ℝ) :
    Integrable (correction ℓ τ l ν) ρ ∧
      |∫ y, correction ℓ τ l ν y ∂ρ| ≤ |l| * ((4*Real.log 2)*K) := by
  have hi : Integrable (totalDensity ℓ ν) ρ := by
    have he : totalDensity ℓ ν = fun y => ∫ z, rateSum ℓ (y+z) ∂ν :=
      funext (totalDensity_eq ν hl)
    rw [he]
    exact (joint_rate_integrable ρ ν hl).integral_prod_left
  have hb := hi.const_mul |l|
  have hc : Integrable (correction ℓ τ l ν) ρ := by
    apply hb.mono' (correction_continuous ν hl ht l).aestronglyMeasurable
    exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact correction_bound ν hl ht l y
  refine ⟨hc,abs_integral_le_integral_abs.trans ?_⟩
  apply (integral_mono hc.abs hb (correction_bound ν hl ht l)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (window_density ρ ν hK hl) (abs_nonneg _)

theorem endpoint_window (ρ ν : Measure (Faces p)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {K : ℝ} (hK : WindowBound ρ K)
    {ℓ τ a : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (ha : 0 < a) (l : ℝ)
    {f : Faces p → Faces p} (hf : Continuous f) (hbd : ∀ y, ‖f y‖ ≤ a) :
    |(∫ y, test ℓ ν y + correction ℓ τ l ν y ∂ρ) -
      ∫ y, test ℓ ν (y-f y) ∂ρ| ≤ K*(2*a) + |l| * ((4*Real.log 2)*K) := by
  obtain ⟨hi,hc⟩ := correction_expectation ρ ν hK hl ht l
  have h0 : Integrable (test ℓ ν) ρ := test_integrable ρ ν ℓ measurable_id
  rw [integral_add h0 hi,add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_sub_comm]; exact move_test ρ ν hK hl ha hf hbd) hc)

theorem solve_endpoint (ρ ν : Measure (Faces p)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {ℓ β τ l a K : ℝ} (hl : 0 < ℓ) (hb : 0 < β)
    (ht : 0 < τ) (ha : 0 < a) (hd : |l| ≤ ℓ/9)
    (hbd : ∀ y, ‖perturb ℓ β τ l ν y‖ ≤ a)
    (hK : WindowBound (ρ.map (solve (perturb_lipschitz ν hl hb ht hd))) K) :
    |(∫ x, pertTest ℓ β τ l ν x (solve (perturb_lipschitz ν hl hb ht hd) x) ∂ρ) -
      ∫ x, test ℓ ν x ∂ρ| ≤ K*(2*a) + |l| * ((4*Real.log 2)*K) := by
  let f := perturb ℓ β τ l ν
  have hf : LipschitzWith (1/3) f := perturb_lipschitz ν hl hb ht hd
  have hm := (solve_lipschitz hf).continuous.measurable
  letI : IsProbabilityMeasure (ρ.map (solve hf)) := isProbabilityMeasure_map hm.aemeasurable
  have h := endpoint_window _ ν hK hl ht ha l hf.continuous hbd
  have h1 : Measurable (fun y => test ℓ ν y + correction ℓ τ l ν y) :=
    (test_measurable ν ℓ).add (correction_continuous ν hl ht l).measurable
  have h2 : Measurable (fun y => test ℓ ν (y-f y)) :=
    (test_measurable ν ℓ).comp (measurable_id.sub hf.continuous.measurable)
  change |(∫ y, test ℓ ν y + correction ℓ τ l ν y ∂ρ.map (solve hf)) -
    ∫ y, test ℓ ν (y-f y) ∂ρ.map (solve hf)| ≤ _ at h
  rw [integral_map hm.aemeasurable h1.aestronglyMeasurable,
    integral_map hm.aemeasurable h2.aestronglyMeasurable] at h
  have he (x) : solve hf x - f (solve hf x) = x := sub_eq_of_eq_add (solve_eq hf x)
  simp only [he] at h
  have eq (x) := pertTest_eq ν hl hb ht (l:=l) (solve_eq hf x)
  change |(∫ x, pertTest ℓ β τ l ν x (solve hf x) ∂ρ) - _| ≤ _
  simp only [eq]
  exact h
end SharpV9
