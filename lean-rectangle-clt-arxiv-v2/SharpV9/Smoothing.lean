import SharpV9.Mixture

/-! The Gaussian smoothing can be postponed. The total weight estimate
holds after any independent convolution on all signed faces. -/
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

def faceDensity (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p) (i : Face p) :=
  ∫ z, weight ℓ (x+z) i ∂ν

def totalDensity (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p) :=
  ∑ i, faceDensity ℓ ν x i

theorem weight_integrable (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (i : Face p) :
    Integrable (fun z => weight ℓ (x+z) i) ν := by
  refine (integrable_const (1/ℓ)).mono'
    ((weight_continuous ℓ i).comp (continuous_const.add continuous_id)).aestronglyMeasurable ?_
  filter_upwards with z
  change ‖weight ℓ (x+z) i‖ ≤ 1/ℓ
  rw [Real.norm_eq_abs,abs_of_pos (weight_bounds hl _ _).1]
  exact (weight_bounds hl _ _).2

theorem faceDensity_bounds (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (i : Face p) :
    0 ≤ faceDensity ℓ ν x i ∧ faceDensity ℓ ν x i ≤ 1/ℓ := by
  unfold faceDensity
  refine ⟨integral_nonneg (fun z => (weight_bounds hl _ _).1.le), ?_⟩
  simpa only [integral_const, measureReal_univ_eq_one,one_smul] using
    integral_mono (weight_integrable ν hl x i) (integrable_const (1/ℓ))
      (fun z => (weight_bounds hl _ _).2)

theorem totalDensity_eq (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) :
    totalDensity ℓ ν x = ∫ z, rateSum ℓ (x+z) ∂ν := by
  unfold totalDensity faceDensity
  rw [←integral_finset_sum _ (fun i _ => weight_integrable ν hl x i)]
  simp only [weight_sum]

theorem joint_rate_integrable (ρ ν : Measure (Faces p)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {ℓ : ℝ} (hl : 0 < ℓ) :
    Integrable (fun r : Faces p × Faces p => rateSum ℓ (r.1+r.2)) (ρ.prod ν) := by
  refine (integrable_const (1/ℓ)).mono'
    ((rate_continuous ℓ).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable ?_
  filter_upwards with r
  change ‖rateSum ℓ (r.1+r.2)‖ ≤ 1/ℓ
  rw [Real.norm_eq_abs,abs_of_nonneg (rate_bounds hl _).1]
  exact (rate_bounds hl _).2

theorem window_density (ρ ν : Measure (Faces p)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {K : ℝ} (hK : WindowBound ρ K) {ℓ : ℝ} (hl : 0 < ℓ) :
    (∫ y, totalDensity ℓ ν y ∂ρ) ≤ (4*Real.log 2)*K := by
  have h := joint_rate_integrable ρ ν hl
  simp only [totalDensity_eq ν hl]
  rw [← integral_prod _ h, integral_prod_symm _ h]
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono h.integral_prod_right (integrable_const ((4*Real.log 2)*K))
      (fun z => window_rate ρ hK hl z)

theorem group_density (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) (b : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p)
    {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    {B C : ℝ} (hB : 0 < B) (hd : δ ≤ B) (hC : 0 ≤ C)
    (hbd : ∀ y, ‖f y‖ ≤ C*B) (x : Vector p)
    (ν : Measure (Faces p)) [IsProbabilityMeasure ν] :
    (∫ y, totalDensity s.bandwidth ν y ∂displacedLaw (groupLaw μ ξ t g (!b)) s hf B x)
      ≤ (4*Real.log 2)*((4+4*(C+1))*shellFactor μ ξ A) := by
  letI := group_probability h g (!b) ht
  exact window_density _ ν (group_window h hp hg b ht A s hf hB hd hC hbd x)
    s.bandwidth_pos
end SharpV9
