import SharpV9.Early

/-! Transfer the broader logistic rate to the exact input law.
The deterministic early bound can then be averaged using the
same window estimate as in the endpoint argument. -/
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


def maskRate (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (a t : ℝ)
    (z : Vector p) (v : ℝ) :=
  rateSum a (solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v))

theorem maskRate_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (a : ℝ) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskRate s A hb ht hd a r.1 r.2.1 r.2.2) :=
  (rate_continuous a).comp (mask_solution_continuous s A hb ht hd)

theorem averaged_rate (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t a : ℝ} (ha : 0 < a) (hb : 0 < β) (ht : 0 < τ)
    (hd : |l| ≤ s.bandwidth/9) (hm : t ∈ Icc (0:ℝ) (1/2))
    (had : Admissible s.bandwidth β τ (noise A t)) :
    selectorValue μ ξ (maskRate s A hb ht hd a) t ≤ (4*Real.log 2)*densityFactor μ ξ A := by
  letI := input_probability h s hm
  have hf := perturb_lipschitz (noise A t) s.bandwidth_pos hb ht hd
  let ρ := (inputLaw s μ ξ t).map (solve hf)
  have hsol := (solve_lipschitz hf).continuous
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_map hsol.measurable.aemeasurable
  have hw : WindowBound ρ (densityFactor μ ξ A) :=
    raw_window h hp hg hm A s hδ hf (perturb_bound hp s.bandwidth_pos had hd)
  have he := window_rate ρ hw ha 0
  simp only [add_zero] at he
  unfold ρ at he
  rw [integral_map hsol.measurable.aemeasurable (rate_continuous a).aestronglyMeasurable] at he
  let G := fun u y => rateSum a (solvedAt A s.bandwidth_pos hb ht hd u y)
  have hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2) :=
    (rate_continuous a).comp (joint_solution A s.bandwidth_pos hb ht hd)
  have hbd (u y) : ‖G u y‖ ≤ 1/a := by
    rw [Real.norm_eq_abs,abs_of_nonneg (rate_bounds ha _).1]
    exact (rate_bounds ha _).2
  apply le_trans _ he
  change _ ≤ (∫ x, G t x ∂inputLaw s μ ξ t)
  rw [input_selector μ h.measurable s (G:=G) hc hbd ⟨hm.1,by linarith [hm.2]⟩]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m _
  rw [maskMean,integral_prod _ (mask_integrable h m (g:=maskRate s A hb ht hd a)
    (maskRate_continuous s A hb ht hd a) t)]
  rfl

theorem early_error (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {τ l t : ℝ} (ht : 0 < τ)
    (hd : |l| ≤ s.bandwidth/9) (hm : t ∈ Icc (0:ℝ) (1/2))
    (had : Admissible s.bandwidth s.bandwidth τ (noise A t))
    (hs : t ≤ timeScale p s.bandwidth) :
    regError μ ξ s A s.bandwidth_pos ht hd t ≤
      earlyFactor p s.bandwidth * ((4*Real.log 2)*densityFactor μ ξ A) := by
  let a := broadScale p s.bandwidth
  let C := earlyFactor p s.bandwidth
  have hC : 0 ≤ C := div_nonneg (by positivity) (timeScale_pos hp s.bandwidth_pos).le
  have ha := broadScale_pos hp s.bandwidth_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (averaged_rate h hp hg s hδ A ha s.bandwidth_pos ht hd hm had) hC)
  rw [regError_eq h,selectorValue,selectorValue,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (Kane.maskWeight_nonneg
    (thinningProbability_nonneg (by linarith [hm.2])) (thinningProbability_le_one hm.1) m)
  have hi := mask_integrable h m (g:=maskRate s A s.bandwidth_pos ht hd a)
    (maskRate_continuous s A s.bandwidth_pos ht hd a) t
  unfold maskMean
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul C) ?_
  · filter_upwards with r
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      lossTerm_nonneg (density_strict _ s.bandwidth_pos _ _) ht _))
  · filter_upwards with r
    exact early_mask s A hp hA ht hd had hs (maskObservationSum ξ m r.1) r.2
end SharpV9
