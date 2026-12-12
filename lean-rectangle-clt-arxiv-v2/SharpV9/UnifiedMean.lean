import SharpV9.UnifiedLoss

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


def marginalSum (a : ℝ) (y : Faces p) := ∑ i, oneFace a (y i)

theorem marginalSum_cont (a : ℝ) : Continuous (marginalSum (p:=p) a) := by
  unfold marginalSum
  exact continuous_finset_sum _ fun i _ => (oneFace_cont a).comp (continuous_apply i)

theorem marginalSum_bounds {a : ℝ} (ha : 0 < a) (y : Faces p) :
    0 ≤ marginalSum a y ∧ marginalSum a y ≤ 2*(p:ℝ)*(1/a) := by
  refine ⟨Finset.sum_nonneg fun _ _ => (oneFace_bounds ha _).1,?_⟩
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (oneFace_bounds ha (y i)).2)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,face_count]

def maskMarginal (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (a t : ℝ)
    (z : Vector p) (v : ℝ) :=
  marginalSum a (solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v))

theorem maskMarginal_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (a : ℝ) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskMarginal s A hb ht hd a r.1 r.2.1 r.2.2) :=
  (marginalSum_cont a).comp (mask_solution_continuous s A hb ht hd)

theorem averaged_marginal (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t a : ℝ} (ha : 0 < a) (hb : 0 < β) (ht : 0 < τ)
    (hd : |l| ≤ s.bandwidth/9) (hm : t ∈ Icc (0:ℝ) (1/2))
    (had : Admissible s.bandwidth β τ (noise A t)) :
    selectorValue μ ξ (maskMarginal s A hb ht hd a) t ≤ 2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A) := by
  letI := input_probability h s hm
  have hf := perturb_lipschitz (noise A t) s.bandwidth_pos hb ht hd
  let ρ := (inputLaw s μ ξ t).map (solve hf)
  have hsol := (solve_lipschitz hf).continuous
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_map hsol.measurable.aemeasurable
  have hw : WindowBound ρ (densityFactor μ ξ A) :=
    raw_window h hp hg hm A s hδ hf (perturb_bound hp s.bandwidth_pos had hd)
  have he : (∫ x, marginalSum a x ∂ρ) ≤ 2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A) := by
    have hi (i : Face p) : Integrable (fun y => oneFace a (y i)) ρ := by
      apply (integrable_const (1/a)).mono' ((oneFace_cont a).comp (continuous_apply i)).aestronglyMeasurable
      filter_upwards with y
      change ‖oneFace a (y i)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (oneFace_bounds ha _).1]
      exact (oneFace_bounds ha _).2
    unfold marginalSum
    rw [integral_finset_sum _ (fun i _ => hi i)]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => coordinate_rate ρ hw i ha)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,face_count]
  unfold ρ at he
  rw [integral_map hsol.measurable.aemeasurable (marginalSum_cont a).aestronglyMeasurable] at he
  let G := fun u y => marginalSum a (solvedAt A s.bandwidth_pos hb ht hd u y)
  have hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2) :=
    (marginalSum_cont a).comp (joint_solution A s.bandwidth_pos hb ht hd)
  have hbd (u y) : ‖G u y‖ ≤ 2*(p:ℝ)*(1/a) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (marginalSum_bounds ha _).1]
    exact (marginalSum_bounds ha _).2
  apply le_trans _ he
  change _ ≤ (∫ x, G t x ∂inputLaw s μ ξ t)
  rw [input_selector μ h.measurable s (G:=G) hc hbd ⟨hm.1,by linarith [hm.2]⟩]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m _
  rw [maskMean,integral_prod _ (mask_integrable h m (g:=maskMarginal s A hb ht hd a)
    (maskMarginal_continuous s A hb ht hd a) t)]
  rfl


theorem unified_error (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i, corr A i i = 1) {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ)
    (hd : |l| ≤ s.bandwidth/9) (hm : t ∈ Ioc (0:ℝ) (1/2))
    (had : Admissible s.bandwidth β τ (noise A t)) :
    regError μ ξ s A hb ht hd t ≤
      fourthFactor*Real.sqrt τ*t^(-(3/4:ℝ)) * (2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A)) := by
  let a := 4*(s.bandwidth+Real.sqrt t)
  let C := fourthFactor*Real.sqrt τ*t^(-(3/4:ℝ))
  have hC : 0 ≤ C := by
    have h1 := fourthFactor_pos
    have h2 := hm.1
    unfold C
    positivity
  have ha : 0 < a := by have hh := s.bandwidth_pos; unfold a; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (averaged_marginal h hp hg s hδ A ha hb ht hd ⟨hm.1.le,hm.2⟩ had) hC)
  rw [regError_eq h,selectorValue,selectorValue,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (Kane.maskWeight_nonneg
    (thinningProbability_nonneg (by linarith [hm.2])) (thinningProbability_le_one hm.1.le) m)
  have hi := mask_integrable h m (g:=maskMarginal s A hb ht hd a)
    (maskMarginal_continuous s A hb ht hd a) t
  unfold maskMean
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul C) ?_
  · filter_upwards with r
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      lossTerm_nonneg (density_strict _ s.bandwidth_pos _ _) ht _))
  · filter_upwards with r
    let y := solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t (maskObservationSum ξ m r.1) r.2)
    change maskLoss s A hb ht hd t (maskObservationSum ξ m r.1) r.2 ≤ C * marginalSum a y
    rw [marginalSum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => unified_face_loss A hA hm.1 s.bandwidth_pos ht y i

end SharpV9
