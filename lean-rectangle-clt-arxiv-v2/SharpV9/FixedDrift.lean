import SharpV9.CovWindow

/-! For every fixed group total v, integrate the drift against a
score law with a window estimate. The only geometric term left in
the bound is the expectation of the smooth weighted ridge. -/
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

open Matrix

theorem entry_integrable (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (i j : Face p) :
    Integrable (fun y => faceHessian ℓ (noise A t) y i j) ρ := by
  let v : Faces p := Pi.single j 1
  have hc : Continuous (fun r : ℝ × Faces p => faceHessian ℓ (noise A r.1) r.2 i j) :=
    noise_continuous A (weightAction_continuous ℓ v i) (fun y => weightAction_norm hl y v i)
  have hm := freeze_time (fun t y => faceHessian ℓ (noise A t) y i j) hc t
  apply (integrable_const (1/ℓ*(3*‖v‖/ℓ))).mono' hm.aestronglyMeasurable
  filter_upwards with y
  exact (norm_integral_le_of_norm_le_const (μ:=noise A t)
    (f:=fun z => weightAction ℓ (y+z) v i)
    (ae_of_all _ fun _ => weightAction_norm hl _ v i)).trans (by simp)

theorem covDrift_integrable (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (v : Faces p) :
    Integrable (fun y => covDrift A ℓ t y v) ρ := by
  simp only [covDrift, Matrix.mul_apply]
  apply integrable_finset_sum
  intro i _
  apply Integrable.const_mul
  exact integrable_finset_sum _ fun j _ => (entry_integrable ρ A t hl i j).mul_const _

theorem smoothRidge_integrable (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    Integrable (smoothRidge A ℓ t) ρ := by
  unfold smoothRidge
  apply Integrable.div_const
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  apply Integrable.const_mul
  by_cases he : i=j
  · simp only [pairD,if_pos he]
    exact integrable_zero _ _ _
  · simp only [pairD,if_neg he]
    exact (entry_integrable ρ A t hl i j).neg

theorem fixed_drift_bound (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (hw : WindowBound ρ K) (hK : 0 ≤ K) (hp : 1 ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ j, (A*A.transpose) j j = 1)
    (hdiag : ∀ i, corr A i i = 1)
    {t ℓ : ℝ} (ht : 0 < t) (hl : 0 < ℓ) (v : Faces p)
    {U W : ℝ} (hW : 0 ≤ W)
    (hv : ∀ i j, |v i+v j| ≤ U * Real.sqrt (1+corr A i j) + W) :
    (∫ y, |∑ i, totalGradient ℓ (noise A t) y i * v i| ∂ρ) ≤
      (4*Real.log 2)*K * (‖v‖ * (2*Real.sqrt (dimensionLog p))) / Real.sqrt t +
      (U*(∫ y, smoothRidge A ℓ t y ∂ρ) + W*((4*Real.log 2)*K*(3/ℓ))) := by
  have hi : Integrable (totalDensity ℓ (noise A t)) ρ := by
    have h := (joint_rate_integrable ρ (noise A t) hl).integral_prod_left
    have he : totalDensity ℓ (noise A t) = fun y =>
        ∫ z, rateSum ℓ (y+z) ∂noise A t := funext (totalDensity_eq _ hl)
    rw [he]
    exact h
  have hc := (covDrift_integrable ρ A t hl v).abs
  have hr := (smoothRidge_integrable ρ A t hl).const_mul U
  have hq := (hi.mul_const (3/ℓ)).const_mul W
  apply le_trans _ (add_le_add (cov_window_bound ρ hw hK hp A hA ht hl v)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (window_density ρ (noise A t) hw hl) (by positivity : 0 ≤ 3/ℓ)) hW)))
  rw [←integral_const_mul,←integral_mul_const,←integral_const_mul,←integral_add hr hq]
  have hb : Integrable (fun y =>
      U*smoothRidge A ℓ t y + W*(totalDensity ℓ (noise A t) y*(3/ℓ))) ρ := hr.add hq
  rw [←integral_add hc hb]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hc.add hb) ?_
  filter_upwards with y
  rw [drift_identity A hdiag]
  exact (abs_sub _ _).trans (add_le_add le_rfl (pairDrift_bound A hdiag hl t y v hW hv))
end SharpV9
