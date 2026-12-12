import SharpV9.MeanSplit

/-! A product-law calculation splits the signed drift without introducing
conditional distributions on the underlying probability space. -/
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


theorem split_linear (ν ρ : Measure (Vector p)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hn : Integrable (fun x => ‖x‖) ν) (hr : Integrable (fun x => ‖x‖) ρ)
    {F : Vector p → Vector p → ℝ} (hf : Measurable (fun q : Vector p × Vector p => F q.1 q.2))
    {C : ℝ} (hb : ∀ x y, ‖F x y‖ ≤ C*‖x‖)
    (ha : ∀ x y z, F (x+y) z = F x z + F y z) :
    (∫ q, F (q.1+q.2) (q.1+q.2) ∂ν.prod ρ) =
      (∫ x, ∫ y, F x (x+y) ∂ρ ∂ν) + (∫ y, ∫ x, F y (y+x) ∂ν ∂ρ) := by
  have hi : Integrable (fun q => F q.1 (q.1+q.2)) (ν.prod ρ) := by
    apply (hn.mul_prod (integrable_const C)).mono'
      (hf.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aestronglyMeasurable
    filter_upwards with q
    exact (hb _ _).trans (mul_comm _ _).le
  have hj : Integrable (fun q => F q.2 (q.1+q.2)) (ν.prod ρ) := by
    apply ((integrable_const C).mul_prod hr).mono'
      (hf.comp (measurable_snd.prodMk (measurable_fst.add measurable_snd))).aestronglyMeasurable
    filter_upwards with q
    exact hb _ _
  simp_rw [ha]
  rw [integral_add hi hj,integral_prod _ hi,integral_prod_symm _ hj]
  simp only [add_comm]

def groupDrift (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (g : Fin n → Bool) (b : Bool) :=
  ∫ x, ∫ y, driftShift s A hb ht hd t x (x+y)
    ∂groupLaw μ ξ t g (!b) ∂groupLaw μ ξ t g b

theorem group_drift_identity (h : BoundedIndependentHypotheses μ ξ δ) (g : Fin n → Bool)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) (1/2)) :
    meanDrift μ ξ s t (driftField s A hb ht hd t) =
      groupDrift μ ξ s A hb ht hd t g true + groupDrift μ ξ s A hb ht hd t g false := by
  letI := group_probability h g true hm
  letI := group_probability h g false hm
  have hm' := driftShift_measurable s A hb ht hd t
  have he : Measurable (fun x : Vector p => (x,x)) := measurable_id.prodMk measurable_id
  rw [raw_drift h s A hb ht hd ⟨hm.1,by linarith [hm.2]⟩,raw_split h g hm]
  rw [integral_map (f:=fun x => driftShift s A hb ht hd t x x)
    (measurable_fst.add measurable_snd).aemeasurable (hm'.comp he).aestronglyMeasurable]
  exact split_linear _ _ (group_norm_integrable h g true hm) (group_norm_integrable h g false hm)
    (F:=driftShift s A hb ht hd t) hm' (driftShift_bound s A hb ht hd t)
      (driftShift_add s A hb ht hd t)
end SharpV9
