import SharpV9.GroupAverage
import SharpV9.Ridge
import RectangleCLTArxivV1.PositiveGammaMeans

/-! In the outward tube the admissible width is inversely proportional
to the Gaussian radius. The window estimate therefore uses only its first moment. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

def tubeTest (σ : ℝ) (a : Faces p) (r : ℝ) (y : Faces p) :=
  (window a (σ/r)).indicator (fun _ => r^2) y

theorem tube_measurable (σ : ℝ) {a : Ω → Faces p} {r : Ω → ℝ} {y : Ω → Faces p}
    (ha : Measurable a) (hr : Measurable r) (hy : Measurable y) :
    Measurable (fun z => tubeTest σ (a z) (r z) (y z)) := by
  have hm (i : Face p) := ((measurable_pi_apply i).comp hy).sub ((measurable_pi_apply i).comp ha)
  have hs : MeasurableSet {z | y z ∈ window (a z) (σ/r z)} := by
    change MeasurableSet {z | (∀ i, y z i - a z i ≤ σ/r z) ∧ ∃ i, 0 ≤ y z i - a z i}
    simp only [setOf_and,setOf_forall,setOf_exists]
    exact (MeasurableSet.iInter fun i =>
      measurableSet_le (hm i) (measurable_const.div hr)).inter
      (MeasurableSet.iUnion fun i => measurableSet_le measurable_const (hm i))
  convert (hr.pow_const 2).indicator hs using 1

theorem tube_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℝ)
    {a : Ω → Faces p} {r : Ω → ℝ} {y : Ω → Faces p}
    (ha : Measurable a) (hr : Measurable r) (hy : Measurable y)
    (hi : Integrable (fun z => r z ^ 2) μ) :
    Integrable (fun z => tubeTest σ (a z) (r z) (y z)) μ := by
  refine hi.mono' (tube_measurable σ ha hr hy).aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : y z ∈ window (a z) (σ/r z)
  · rw [tubeTest,indicator_of_mem hz,Real.norm_of_nonneg (sq_nonneg _)]
  · rw [tubeTest,indicator_of_not_mem hz,norm_zero]; exact sq_nonneg _

theorem window_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ] {K σ : ℝ}
    (hw : WindowBound ρ K) (hs : 0 < σ)
    {a : Ω → Faces p} {r : Ω → ℝ} (ha : Measurable a) (hr : Measurable r)
    (hp : ∀ z, 0 < r z) (hi : Integrable (fun z => r z ^ 2) μ) (hj : Integrable r μ) :
    Integrable (fun y => ∫ z, tubeTest σ (a z) (r z) y ∂μ) ρ ∧
    (∫ y, ∫ z, tubeTest σ (a z) (r z) y ∂μ ∂ρ) ≤ K*σ*(∫ z, r z ∂μ) := by
  have h2 : Integrable (fun z : Faces p × Ω => r z.2 ^ 2) (ρ.prod μ) := by
    simpa only [one_mul] using (integrable_const (μ:=ρ) (1:ℝ)).mul_prod hi
  have ht := tube_integrable (ρ.prod μ) σ (ha.comp measurable_snd) (hr.comp measurable_snd)
    measurable_fst h2
  refine ⟨ht.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=fun y z => tubeTest σ (a z) (r z) y) ht,←integral_const_mul]
  apply integral_mono ht.integral_prod_right (hj.const_mul _)
  intro z
  have hz := hp z
  change (∫ y, tubeTest σ (a z) (r z) y ∂ρ) ≤ K*σ*r z
  unfold tubeTest
  rw [integral_indicator_const _ (window_measurable _ _),smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hw _ _ (div_pos hs hz)) (sq_nonneg _)).trans_eq
    (by field_simp; ring)
end SharpV9
