import SharpV9.Time

/-! Average over a single fixed Gaussian law. Joint continuity of the
test and all the face densities then includes time zero, even in the
presence of a singular covariance matrix. -/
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

open FaceSmoother Filter Topology
open scoped NNReal

theorem noise_integral (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ)
    {g : Faces p → ℝ} (hg : Measurable g) :
    (∫ z, g z ∂noise A t) =
      ∫ z, g (signs (Real.sqrt t • z)) ∂gaussianLaw A := by
  rw [noise,integral_map signs_continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  exact (integral_gaussianLaw_smul A (Real.sqrt t) (g ∘ signs)
    (hg.comp signs_continuous.measurable)).symm

theorem noise_continuous (A : Matrix (Fin p) (Fin p) ℝ)
    {g : Faces p → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ z, ‖g z‖ ≤ M) :
    Continuous (fun r : ℝ × Faces p => ∫ z, g (r.2+z) ∂noise A r.1) := by
  have he (r : ℝ × Faces p) := noise_integral A r.1
    (g:=fun z => g (r.2+z)) (hg.measurable.comp (measurable_const.add measurable_id))
  simp_rw [he]
  apply continuous_of_dominated (bound:=fun _ => M)
  · intro r
    exact (hg.comp (continuous_const.add
      (signs_continuous.comp (continuous_const.smul continuous_id)))).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hb _
  · exact integrable_const _
  · apply ae_of_all
    intro z
    exact hg.comp (continuous_snd.add (signs_continuous.comp
      (continuous_fst.sqrt.smul continuous_const)))

theorem joint_test (A : Matrix (Fin p) (Fin p) ℝ) (ℓ : ℝ) :
    Continuous (fun r : ℝ × Faces p => test ℓ (noise A r.1) r.2) := by
  apply (noise_continuous A (logistic_continuous ℓ) (M:=1) _).neg
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (logistic_bounds ℓ z).1]
  exact (logistic_bounds ℓ z).2

theorem joint_density (A : Matrix (Fin p) (Fin p) ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (i : Face p) :
    Continuous (fun r : ℝ × Faces p => faceDensity ℓ (noise A r.1) r.2 i) := by
  apply noise_continuous A (weight_continuous ℓ i) (M:=1/ℓ)
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (weight_bounds hl z i).1]
  exact (weight_bounds hl z i).2

theorem joint_perturb (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (l : ℝ) :
    Continuous (fun r : ℝ × Faces p => perturb ℓ β τ l (noise A r.1) r.2) := by
  apply _root_.continuous_pi
  intro i
  unfold perturb logSlope
  apply continuous_const.mul
  apply Continuous.log (continuous_const.mul ((joint_density A hl i).add continuous_const))
  intro r
  have := (faceDensity_bounds (noise A r.1) hl r.2 i).1
  exact ne_of_gt (by positivity)

theorem joint_correction (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (l : ℝ) :
    Continuous (fun r : ℝ × Faces p => correction ℓ τ l (noise A r.1) r.2) := by
  unfold correction
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  have h := joint_density A hl i
  apply Continuous.sub _ h
  apply continuous_const.mul
  apply Continuous.log ((h.add continuous_const).div_const _)
  intro r
  have := (faceDensity_bounds (noise A r.1) hl r.2 i).1
  exact ne_of_gt (by positivity)

theorem continuous_solve {X : Type*} [TopologicalSpace X] {f : X → Faces p → Faces p}
    (hf : ∀ t, LipschitzWith (1/3) (f t)) (hc : ∀ y, Continuous (fun t => f t y))
    {x : X → Faces p} (hx : Continuous x) :
    Continuous (fun t => solve (hf t) (x t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let y := solve (hf t) (x t)
  have h : Continuous (fun r => dist y (x r + f r y) / (1 - ((1/3 : ℝ≥0):ℝ))) :=
    (continuous_const.dist (hx.add (hc y))).div_const _
  have h0 : dist y (x t + f t y) = 0 := dist_eq_zero.mpr (solve_eq (hf t) (x t))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := h.tendsto t
  simp only [h0,zero_div] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) hlim
  rw [dist_comm]
  exact (contraction (hf r) (x r)).dist_fixedPoint_le y

theorem joint_solution (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) :
    Continuous (fun r : ℝ × Faces p =>
      solve (perturb_lipschitz (noise A r.1) hl hb ht hd) r.2) := by
  apply continuous_solve (f:=fun r : ℝ × Faces p => perturb ℓ β τ l (noise A r.1))
    (fun r => perturb_lipschitz _ hl hb ht hd) _ continuous_snd
  intro y
  exact (joint_perturb A hl hb ht l).comp (continuous_fst.prodMk continuous_const)

end SharpV9
