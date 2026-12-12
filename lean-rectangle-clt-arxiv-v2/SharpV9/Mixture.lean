import SharpV9.Density
import SharpV9.Logistic

/-! A finite difference of the public smoother at ±ℓ log 2 bounds
its total weight. Random thresholds reduce that difference to a
single window of length 2ℓ log 2, with no limiting argument. -/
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

theorem section_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Integrable (fun x => ρ.real {y | (x,y) ∈ E}) ν := by
  have hi := (integrable_const (μ:=ν.prod ρ) (1:ℝ)).indicator hE
  apply hi.integral_prod_left.congr
  filter_upwards with x
  have he : MeasurableSet {y | (x,y) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  exact integral_indicator_one he

theorem lower_difference (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (hK : WindowBound ρ K) (ℓ : ℝ) (z : Faces p)
    {a : ℝ} (ha : 0 < a) :
    (ρ.prod (exponentialRectangleLaw p)).real (lowerEvent ℓ z a) -
    (ρ.prod (exponentialRectangleLaw p)).real (lowerEvent ℓ z (-a)) ≤ K*(2*a) := by
  let E := lowerEvent ℓ z a \ lowerEvent ℓ z (-a)
  have hE : MeasurableSet E := (lower_measurable _ _ _).diff (lower_measurable _ _ _)
  have hsub : lowerEvent ℓ z (-a) ⊆ lowerEvent ℓ z a :=
    fun _ hr i => (hr i).trans (by linarith)
  let ν := exponentialRectangleLaw p
  rw [← measureReal_diff hsub (lower_measurable _ _ _)]
  change (ρ.prod ν).real E ≤ _
  have hswap : (ρ.prod ν).real E = (ν.prod ρ).real (Prod.swap ⁻¹' E) := by
    rw [← Measure.prod_swap (μ:=ν) (ν:=ρ), Measure.real, Measure.map_apply measurable_swap hE]
    rfl
  have hm := hE.preimage measurable_swap
  rw [hswap, section_integral ν ρ hm]
  have hi := section_integrable ν ρ hm
  have bound (e : ℝ × Faces p) :
      ρ.real {y | (e,y) ∈ Prod.swap ⁻¹' E} ≤ K*(2*a) := by
    apply le_trans _ (hK (fun i => cutoff ℓ e i - z i - a) _ (by positivity))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy
    change (∀ i, y i+z i ≤ cutoff ℓ e i+a) ∧ ¬(∀ i, y i+z i ≤ cutoff ℓ e i+ -a) at hy
    constructor
    · intro i
      dsimp only
      linarith only [hy.1 i]
    · obtain ⟨i,hi'⟩ := not_forall.mp hy.2
      refine ⟨i,?_⟩
      dsimp only
      linarith only [hi']
  simpa only [integral_const, measureReal_univ_eq_one,one_smul] using
    integral_mono hi (integrable_const (K*(2*a))) bound

theorem rate_bounds {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) :
    0 ≤ rateSum ℓ y ∧ rateSum ℓ y ≤ 1/ℓ := by
  have h := logistic_bounds ℓ y
  unfold rateSum
  exact ⟨div_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2)) hl.le,
    div_le_div_of_nonneg_right (by nlinarith [h.2,sq_nonneg (logistic ℓ y)]) hl.le⟩

theorem rate_continuous (ℓ : ℝ) : Continuous (rateSum (p:=p) ℓ) := by
  have h := logistic_continuous (p:=p) ℓ
  unfold rateSum
  fun_prop

theorem rate_integrable (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {ℓ : ℝ} (hl : 0 < ℓ) (z : Faces p) :
    Integrable (fun y => rateSum ℓ (y+z)) ρ := by
  apply (integrable_const (1/ℓ)).mono'
    ((rate_continuous ℓ).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  filter_upwards with y
  change ‖rateSum ℓ (y+z)‖ ≤ 1/ℓ
  rw [Real.norm_eq_abs, abs_of_nonneg (rate_bounds hl _).1]
  exact (rate_bounds hl _).2

theorem window_rate (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (hK : WindowBound ρ K) {ℓ : ℝ} (hl : 0 < ℓ) (z : Faces p) :
    (∫ y, rateSum ℓ (y+z) ∂ρ) ≤ (4*Real.log 2)*K := by
  let a := ℓ * Real.log 2
  have ha : 0 < a := mul_pos hl (Real.log_pos (by norm_num))
  let ν := exponentialRectangleLaw p
  let P (u : ℝ) (y : Faces p) := ν.real {e | (y,e) ∈ lowerEvent ℓ z u}
  have hi (u) : Integrable (P u) ρ := section_integrable ρ ν (lower_measurable _ _ _)
  have hh (y : Faces p) : rateSum ℓ (y+z) * ℓ ≤ 2*(P a y - P (-a) y) := by
    rw [rateSum,div_mul_cancel₀ _ hl.ne',← model_F hl]
    unfold P ν
    rw [← shift_probability_faces hl,← shift_probability_faces hl]
    simpa only [a,neg_mul,model] using
      ((model hl (y+z)).smallerEnvelope_le_finite_difference 0)
  have ht := integral_mono ((rate_integrable ρ hl z).mul_const ℓ)
    (((hi a).sub (hi (-a))).const_mul 2) hh
  simp only [Pi.sub_apply,integral_mul_const,integral_const_mul,integral_sub (hi a) (hi (-a))] at ht
  have hb := lower_difference ρ hK ℓ z ha
  rw [section_integral _ _ (lower_measurable _ _ _),
    section_integral _ _ (lower_measurable _ _ _)] at hb
  change (∫ y, P a y ∂ρ) - (∫ y, P (-a) y ∂ρ) ≤ K*(2*a) at hb
  apply le_of_mul_le_mul_right _ hl
  apply ht.trans
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
    (by unfold a; exact le_of_eq (by ring))
end SharpV9
