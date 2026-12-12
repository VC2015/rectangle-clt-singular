import SharpV9.WeightedCauchy
import SharpV9.ScoreJensen
import SharpV9.UnifiedMean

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


/-- Normalize the square root only to keep the window constant separate. -/
def rootRate (ℓ r x : ℝ) :=
  Real.sqrt (doubleFace ℓ r x) / (256*Real.exp 1*Real.sqrt (ℓ+r))

theorem root_rate_cont {ℓ : ℝ} (hl : 0 < ℓ) (r : ℝ) :
    Continuous (rootRate ℓ r) := (double_cont ℓ r hl).sqrt.div_const _

theorem root_rate_bound {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ rootRate ℓ r x ∧ rootRate ℓ r x ≤ 1/ℓ := by
  unfold rootRate
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) hl, one_mul]
  have h1 : Real.sqrt (doubleFace ℓ r x)*ℓ ≤ Real.sqrt ℓ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (doubleFace_nn hl _ _),Real.sq_sqrt hl.le]
    apply (mul_le_mul_of_nonneg_right (double_bounded hl _ _) (sq_nonneg _)).trans
    exact le_of_eq (by field_simp; ring)
  exact h1.trans ((Real.sqrt_le_sqrt (le_add_of_nonneg_right hr)).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Real.exp_one_gt_d9])))

theorem root_rate_average (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : WindowBound ρ K) (i : Face p) {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) :
    (∫ y, rootRate ℓ r (y i) ∂ρ) ≤ (4*Real.log 2)*K := by
  unfold rootRate
  rw [integral_div,div_le_iff₀' (by positivity)]
  exact coordinate_root ρ h i hl hr

theorem conditional_face_loss (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    {t ℓ τ : ℝ} (ht : 0 < t) (hl : 0 < ℓ) (hτ : 0 < τ) (y : Faces p) (i : Face p) :
    (∑ j, lossTerm (faceDensity ℓ (noise A t) y i) τ
      ((faceHessian ℓ (noise A t) y * factor A) i j)) ≤
      (fourthFactor*Real.sqrt τ*t^(-(3/4:ℝ))) * rootRate ℓ (Real.sqrt t) (y i) := by
  let a := ℓ+Real.sqrt t
  have ha : 0 < a := by unfold a; positivity
  have hB := doubleFace_nn hl (Real.sqrt t) (y i)
  have hf := score_fourth_conditional A hA t hl y i
  apply (loss_fourth (density_strict _ hl _ _) hτ ha hB _ hf).trans
  have hr : Real.sqrt a / a^2 ≤ t^(-(3/4:ℝ)) := by
    have he : (Real.sqrt (Real.sqrt t))^3 = t^(3/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ht.le,←Real.rpow_mul_natCast ht.le]
      norm_num
    rw [Real.rpow_neg ht.le,←he,←one_div]
    have hh := Real.sqrt_le_sqrt (show Real.sqrt t ≤ a by unfold a; linarith)
    apply le_trans _ (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hh 3))
    exact le_of_eq (by
      rw [div_eq_div_iff (by positivity) (by positivity),←pow_succ',one_mul,
         show (Real.sqrt a)^4 = ((Real.sqrt a)^2)^2 by ring,Real.sq_sqrt ha.le])
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ fourthFactor*Real.sqrt τ*
    rootRate ℓ (Real.sqrt t) (y i) from mul_nonneg (mul_nonneg fourthFactor_pos.le
    (Real.sqrt_nonneg _)) (root_rate_bound hl (Real.sqrt_nonneg _) _).1)
  apply le_trans _ (hh.trans_eq (by ring))
  change Real.sqrt τ * (64*Real.exp 1*Real.sqrt (doubleFace ℓ (Real.sqrt t) (y i))) / a^2 ≤
    fourthFactor*Real.sqrt τ*(Real.sqrt (doubleFace ℓ (Real.sqrt t) (y i)) /
      (256*Real.exp 1*Real.sqrt a))*(Real.sqrt a / a^2)
  unfold fourthFactor
  exact le_of_eq (by field_simp; ring)

def rootSum (a r : ℝ) (y : Faces p) := ∑ i, rootRate a r (y i)

theorem rootSum_cont {a : ℝ} (ha : 0 < a) (r : ℝ) : Continuous (rootSum (p:=p) a r) := by
  unfold rootSum
  exact continuous_finset_sum _ fun i _ => (root_rate_cont ha r).comp (continuous_apply i)

theorem rootSum_bounds {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (y : Faces p) :
    0 ≤ rootSum a r y ∧ rootSum a r y ≤ 2*(p:ℝ)*(1/a) := by
  refine ⟨Finset.sum_nonneg fun _ _ => (root_rate_bound ha hr _).1,?_⟩
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (root_rate_bound ha hr (y i)).2)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,face_count]

def maskRoot (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (a r t : ℝ)
    (z : Vector p) (v : ℝ) :=
  rootSum a r (solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v))

theorem maskRoot_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Continuous (fun z : ℝ × Vector p × ℝ => maskRoot s A hb ht hd a r z.1 z.2.1 z.2.2) :=
  (rootSum_cont ha r).comp (mask_solution_continuous s A hb ht hd)

theorem averaged_root (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hb : 0 < β) (ht : 0 < τ)
    (hd : |l| ≤ s.bandwidth/9) (hm : t ∈ Icc (0:ℝ) (1/2))
    (had : Admissible s.bandwidth β τ (noise A t)) :
    selectorValue μ ξ (maskRoot s A hb ht hd a r) t ≤ 2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A) := by
  letI := input_probability h s hm
  have hf := perturb_lipschitz (noise A t) s.bandwidth_pos hb ht hd
  let ρ := (inputLaw s μ ξ t).map (solve hf)
  have hsol := (solve_lipschitz hf).continuous
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_map hsol.measurable.aemeasurable
  have hw : WindowBound ρ (densityFactor μ ξ A) :=
    raw_window h hp hg hm A s hδ hf (perturb_bound hp s.bandwidth_pos had hd)
  have he : (∫ x, rootSum a r x ∂ρ) ≤ 2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A) := by
    have hi (i : Face p) : Integrable (fun y => rootRate a r (y i)) ρ := by
      apply (integrable_const (1/a)).mono' ((root_rate_cont ha r).comp (continuous_apply i)).aestronglyMeasurable
      filter_upwards with y
      change ‖rootRate a r (y i)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (root_rate_bound ha hr _).1]
      exact (root_rate_bound ha hr _).2
    unfold rootSum
    rw [integral_finset_sum _ (fun i _ => hi i)]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => root_rate_average ρ hw i ha hr)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,face_count]
  unfold ρ at he
  rw [integral_map hsol.measurable.aemeasurable (rootSum_cont ha r).aestronglyMeasurable] at he
  let G := fun u y => rootSum a r (solvedAt A s.bandwidth_pos hb ht hd u y)
  have hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2) :=
    (rootSum_cont ha r).comp (joint_solution A s.bandwidth_pos hb ht hd)
  have hbd (u y) : ‖G u y‖ ≤ 2*(p:ℝ)*(1/a) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (rootSum_bounds ha hr _).1]
    exact (rootSum_bounds ha hr _).2
  apply le_trans _ he
  change _ ≤ (∫ x, G t x ∂inputLaw s μ ξ t)
  rw [input_selector μ h.measurable s (G:=G) hc hbd ⟨hm.1,by linarith [hm.2]⟩]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m _
  rw [maskMean,integral_prod _ (mask_integrable h m (g:=maskRoot s A hb ht hd a r)
    (maskRoot_continuous s A hb ht hd ha r) t)]
  rfl


theorem cs_error (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i, corr A i i = 1) {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ)
    (hd : |l| ≤ s.bandwidth/9) (hm : t ∈ Ioc (0:ℝ) (1/2))
    (had : Admissible s.bandwidth β τ (noise A t)) :
    regError μ ξ s A hb ht hd t ≤
      fourthFactor*Real.sqrt τ*t^(-(3/4:ℝ)) * (2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A)) := by
  let a := s.bandwidth
  let r := Real.sqrt t
  have hr := Real.sqrt_nonneg t
  let C := fourthFactor*Real.sqrt τ*t^(-(3/4:ℝ))
  have hC : 0 ≤ C := by
    have h1 := fourthFactor_pos
    have h2 := hm.1
    unfold C
    positivity
  have ha : 0 < a := s.bandwidth_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (averaged_root h hp hg s hδ A ha hr hb ht hd ⟨hm.1.le,hm.2⟩ had) hC)
  rw [regError_eq h,selectorValue,selectorValue,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (Kane.maskWeight_nonneg
    (thinningProbability_nonneg (by linarith [hm.2])) (thinningProbability_le_one hm.1.le) m)
  have hi := mask_integrable h m (g:=maskRoot s A hb ht hd a r)
    (maskRoot_continuous s A hb ht hd ha r) t
  unfold maskMean
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul C) ?_
  · filter_upwards with r
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      lossTerm_nonneg (density_strict _ s.bandwidth_pos _ _) ht _))
  · filter_upwards with r
    let y := solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t (maskObservationSum ξ m r.1) r.2)
    change maskLoss s A hb ht hd t (maskObservationSum ξ m r.1) r.2 ≤ C * rootSum a (Real.sqrt t) y
    rw [rootSum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => conditional_face_loss A hA hm.1 s.bandwidth_pos ht y i

end SharpV9
