import SharpV9.Window
import SharpV9.Entropy

/-! The common shift removes the additive δ in the boundary estimate.
The first group's sum can be fixed at any deterministic value. -/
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

def WindowBound (ρ : Measure (Faces p)) (K : ℝ) : Prop :=
  ∀ a w, 0 < w → ρ.real (window a w) ≤ K*w

def displacedLaw (ν : Measure (Vector p)) (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) (B : ℝ) (x : Vector p) : Measure (Faces p) :=
  (ν.prod unitShift).map (fun z => perturbed s hf B (x+z.1) z.2)

theorem displaced_measurable (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) (B : ℝ) (x : Vector p) :
    Measurable (fun z : Vector p × ℝ => perturbed s hf B (x+z.1) z.2) :=
  (perturbed_continuous s hf B).measurable.comp
    ((measurable_const.add measurable_fst).prodMk measurable_snd)

instance displaced_probability (ν : Measure (Vector p)) [IsProbabilityMeasure ν]
    (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) (B : ℝ) (x : Vector p) :
    IsProbabilityMeasure (displacedLaw ν s hf B x) :=
  isProbabilityMeasure_map (displaced_measurable s hf B x).aemeasurable

theorem section_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    (ν.prod ρ).real E = ∫ x, ρ.real {y | (x,y) ∈ E} ∂ν := by
  have hi := (integrable_const (μ:=ν.prod ρ) (1:ℝ)).indicator hE
  rw [← integral_indicator_one hE]
  change (∫ z, E.indicator (fun _ => (1:ℝ)) z ∂ν.prod ρ) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  have he : MeasurableSet {y | (x,y) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one he]
  rfl

theorem displacement_window (ν : Measure (Vector p)) [IsProbabilityMeasure ν]
    (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) {B C : ℝ} (hB : 0 < B)
    (hbd : ∀ y, ‖f y‖ ≤ C*B) (x : Vector p) (a : Faces p) {w : ℝ} (hw : 0 < w) :
    (displacedLaw ν s hf B x).real (window a w) ≤ min 1 (2*w/B) *
      ν.real {y | x+y ∈ closedShell (widened s a ((C+1)*B)) (w+2*(C+1)*B)} := by
  let E := (fun z : Vector p × ℝ => perturbed s hf B (x+z.1) z.2) ⁻¹' window a w
  have hE : MeasurableSet E := (window_measurable a w).preimage (displaced_measurable s hf B x)
  let S := {y | x+y ∈ closedShell (widened s a ((C+1)*B)) (w+2*(C+1)*B)}
  have hS : MeasurableSet S := (closedShell_measurable _ _).preimage
    (measurable_const.add measurable_id)
  let M := min 1 (2*w/B)
  have hi := (integrable_const (μ:=ν.prod unitShift) (1:ℝ)).indicator hE
  rw [displacedLaw,Measure.real,Measure.map_apply (displaced_measurable s hf B x)
    (window_measurable a w)]
  change (ν.prod unitShift).real E ≤ M * ν.real S
  rw [← integral_indicator_one hE]
  change (∫ z, E.indicator (fun _ => (1:ℝ)) z ∂ν.prod unitShift) ≤ _
  rw [integral_prod _ hi, mul_comm M,
    ← smul_eq_mul, ← integral_indicator_const M hS]
  apply integral_mono_ae hi.integral_prod_left ((integrable_const M).indicator hS)
  filter_upwards with y
  have he : MeasurableSet {v | (y,v) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have e : (∫ v, E.indicator (fun _ => (1:ℝ)) (y,v) ∂unitShift) =
      unitShift.real {v | (y,v) ∈ E} := integral_indicator_one he
  rw [e]
  exact window_section s hf hB hbd (x+y) a hw

theorem group_window (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) (b : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p)
    {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    {B C : ℝ} (hB : 0 < B) (hd : δ ≤ B) (hC : 0 ≤ C)
    (hbd : ∀ y, ‖f y‖ ≤ C*B) (x : Vector p) :
    WindowBound (displacedLaw (groupLaw μ ξ t g (!b)) s hf B x)
      ((4+4*(C+1))*shellFactor μ ξ A) := by
  letI := group_probability h g (!b) ht
  intro a w hw
  have hk : 0 ≤ shellFactor μ ξ A := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    unfold shellFactor
    positivity
  have he : (C+1)*(shellFactor μ ξ A/(C+1)) = shellFactor μ ξ A :=
    mul_div_cancel₀ _ (by positivity)
  rw [← he,← mul_assoc (4+4*(C+1))] -- associate the coefficient for the floor bound
  apply remove_floor hw hB hd h.delta_nonneg (by positivity) (by positivity)
  rw [he]
  exact (displacement_window _ s hf hB hbd x a hw).trans
    (mul_le_mul_of_nonneg_left (fixed_group_shell h hp hg b ht A _ x (by positivity))
      (by positivity))
end SharpV9
