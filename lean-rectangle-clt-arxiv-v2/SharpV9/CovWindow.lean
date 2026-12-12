import SharpV9.CovScore

/-! The expectation of the covariance part of the drift under any
law satisfying the window bound. A fixed group total may be held
constant throughout. -/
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

def covMajorant (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (v y : Faces p) (z : Vector p) :=
  ‖v‖ * ‖A *ᵥ z‖ * rateSum ℓ (scoreNoise A t y z)

theorem covMajorant_integrable (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (v : Faces p) :
    Integrable (Function.uncurry (covMajorant A ℓ t v)) (ρ.prod (standardGaussian p)) := by
  have hi : Integrable (fun z => ‖A *ᵥ z‖) (standardGaussian p) :=
    (gaussianLaw_integrable_norm A).comp_measurable (measurable_mulVec A)
  have hb := (integrable_const (μ:=ρ) ‖v‖).mul_prod hi
  have hc : Continuous (fun r : Faces p × Vector p => scoreNoise A t r.1 r.2) :=
    continuous_fst.add (continuous_const.smul (continuous_const.matrix_mulVec continuous_snd))
  have hm : Measurable (Function.uncurry (covMajorant A ℓ t v)) :=
    (measurable_const.mul ((measurable_mulVec A).comp measurable_snd).norm).mul
      ((rate_continuous ℓ).comp hc).measurable
  apply (hb.mul_const (1/ℓ)).mono' hm.aestronglyMeasurable
  filter_upwards with r
  have hh := rate_bounds hl (scoreNoise A t r.1 r.2)
  change ‖‖v‖ * ‖A *ᵥ r.2‖ * rateSum ℓ (scoreNoise A t r.1 r.2)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hh.1)]
  exact mul_le_mul_of_nonneg_left hh.2 (by positivity)

theorem covMajorant_mean (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (hw : WindowBound ρ K) (hK : 0 ≤ K) (hp : 1 ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ j, (A*A.transpose) j j = 1)
    (t : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (v : Faces p) :
    (∫ y, ∫ z, covMajorant A ℓ t v y z ∂standardGaussian p ∂ρ) ≤
      (4*Real.log 2)*K * (‖v‖ * (2*Real.sqrt (dimensionLog p))) := by
  rw [integral_integral_swap (covMajorant_integrable ρ A t hl v)]
  have hi : Integrable (fun z => ‖A *ᵥ z‖) (standardGaussian p) :=
    (gaussianLaw_integrable_norm A).comp_measurable (measurable_mulVec A)
  let C := 4*Real.log 2*K
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le) hK
  have he : (∫ z, ‖A *ᵥ z‖ ∂standardGaussian p) ≤ 2*Real.sqrt (dimensionLog p) := by
    have hh := gaussianLaw_integral_norm_le hp A hA
    rwa [gaussianLaw,integral_map (measurable_mulVec A).aemeasurable
      measurable_norm.aestronglyMeasurable] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (norm_nonneg v)) hC)
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_mono (covMajorant_integrable ρ A t hl v).integral_prod_right
    ((hi.const_mul ‖v‖).const_mul C)
  intro z
  change (∫ y, ‖v‖ * ‖A *ᵥ z‖ * rateSum ℓ (y+Real.sqrt t • (factor A *ᵥ z)) ∂ρ) ≤
    C*(‖v‖ * ‖A *ᵥ z‖)
  rw [integral_const_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (window_rate ρ hw hl _) (by positivity)

theorem cov_window_bound (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (hw : WindowBound ρ K) (hK : 0 ≤ K) (hp : 1 ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ j, (A*A.transpose) j j = 1)
    {t ℓ : ℝ} (ht : 0 < t) (hl : 0 < ℓ) (v : Faces p) :
    (∫ y, |covDrift A ℓ t y v| ∂ρ) ≤
      (4*Real.log 2)*K * (‖v‖ * (2*Real.sqrt (dimensionLog p))) / Real.sqrt t := by
  have ht' := Real.sqrt_pos.mpr ht
  rw [le_div_iff₀ ht',mul_comm,←integral_const_mul]
  apply le_trans _ (covMajorant_mean ρ hw hK hp A hA t hl v)
  have hI := covMajorant_integrable ρ A t hl v
  refine integral_mono_of_nonneg (ae_of_all _ (fun y => mul_nonneg ht'.le (abs_nonneg _)))
    hI.integral_prod_left ?_
  filter_upwards [hI.prod_right_ae] with y hy
  change Real.sqrt t * |covDrift A ℓ t y v| ≤ ∫ z, covMajorant A ℓ t v y z ∂standardGaussian p
  have hc := cov_integral A t hl y v
  rw [←abs_of_pos ht',←abs_mul,←hc.2]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hc.1.abs hy (fun z => cov_bound A t hl y v z))

end SharpV9
