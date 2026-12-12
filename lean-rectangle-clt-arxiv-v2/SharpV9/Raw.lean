import SharpV9.Value

/-! Recover the unconditional law of the masked sum from the two groups.
The proof below uses only the law of the two totals. -/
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

def rawLaw (μ : Measure Ω) (ξ : Fin n → Ω → Vector p) (t : ℝ) :=
  (bernoulliArrayLaw μ ξ t).map arraySum

theorem raw_probability (h : BoundedIndependentHypotheses μ ξ δ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : IsProbabilityMeasure (rawLaw μ ξ t) := by
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 (by linarith [ht.2])
  exact isProbabilityMeasure_map (measurable_arraySum p n).aemeasurable

theorem raw_split (h : BoundedIndependentHypotheses μ ξ δ) (g : Fin n → Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    rawLaw μ ξ t =
      ((groupLaw μ ξ t g true).prod (groupLaw μ ξ t g false)).map (fun r => r.1+r.2) := by
  have he := group_pair_law h g true ht
  simp only [Bool.not_true] at he
  rw [←he,Measure.map_map (measurable_fst.add measurable_snd)
    ((group_total_measurable _ _).prodMk (group_total_measurable _ _))]
  have hf : (fun r : Vector p × Vector p => r.1+r.2) ∘
      (fun a => (groupTotal p g true a, groupTotal p g false a)) = arraySum :=
    funext (group_total_sum g true)
  rw [hf]
  rfl

theorem raw_shell (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p) {w : ℝ} (hw : 0 < w) :
    (rawLaw μ ξ t).real (closedShell s w) ≤ shellFactor μ ξ A * (w+δ) := by
  letI := group_probability h g true ht
  letI := group_probability h g false ht
  let E := {r : Vector p × Vector p | r.1+r.2 ∈ closedShell s w}
  have hm : MeasurableSet E :=
    (closedShell_measurable s w).preimage (measurable_fst.add measurable_snd)
  rw [raw_split h g ht,Measure.real,Measure.map_apply (measurable_fst.add measurable_snd)
    (closedShell_measurable s w)]
  change ((groupLaw μ ξ t g true).prod (groupLaw μ ξ t g false)).real E ≤ _
  rw [section_integral _ _ hm]
  have hi := section_integrable (groupLaw μ ξ t g true) (groupLaw μ ξ t g false) hm
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono hi (integrable_const (shellFactor μ ξ A*(w+δ)))
      (fun x => fixed_group_shell h hp hg true ht A s x hw)

def inputLaw (s : FaceSmoother p) (μ : Measure Ω) (ξ : Fin n → Ω → Vector p) (t : ℝ) :=
  ((rawLaw μ ξ t).prod unitShift).map (fun z => faceInput s z.1 (shiftWidth s) z.2)

theorem input_continuous (s : FaceSmoother p) :
    Continuous (fun z : Vector p × ℝ => faceInput s z.1 (shiftWidth s) z.2) := by
  apply _root_.continuous_pi
  intro j
  simp only [faceInput,faceScore,normalDot]
  split_ifs <;> fun_prop

theorem input_probability (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    IsProbabilityMeasure (inputLaw s μ ξ t) := by
  letI := raw_probability h ht
  exact isProbabilityMeasure_map (input_continuous s).measurable.aemeasurable

theorem raw_window (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p) (hd : δ ≤ s.bandwidth)
    {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f) (hbd : ∀ y, ‖f y‖ ≤ 7*shiftWidth s) :
    WindowBound ((inputLaw s μ ξ t).map (solve hf)) (densityFactor μ ξ A) := by
  letI := raw_probability h ht
  have hB : s.bandwidth ≤ shiftWidth s :=
    le_mul_of_one_le_right s.bandwidth_pos.le (log_exp_mul_nat_ge_one hp)
  have hw := s.bandwidth_pos.trans_le hB
  have he : (inputLaw s μ ξ t).map (solve hf) =
      displacedLaw (rawLaw μ ξ t) s hf (shiftWidth s) 0 := by
    rw [inputLaw,Measure.map_map (solve_lipschitz hf).continuous.measurable
      (input_continuous s).measurable]
    simp only [displacedLaw,perturbed,zero_add,Function.comp_def]
  rw [he]
  intro a w hpos
  have hk : 0 ≤ shellFactor μ ξ A := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    unfold shellFactor
    positivity
  have hb := displacement_window (rawLaw μ ξ t) s hf hw hbd 0 a hpos
  simp only [zero_add] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left (raw_shell h hp hg ht A _ (by positivity))
    (by positivity))
  have hv := remove_floor (C:=7+1) (κ:=shellFactor μ ξ A/(7+1)) hpos hw (hd.trans hB)
    h.delta_nonneg (by norm_num) (by positivity) (p:=(displacedLaw (rawLaw μ ξ t) s hf (shiftWidth s) 0).real (window a w)) (by
      rw [mul_div_cancel₀ _ (by norm_num : (7:ℝ)+1 ≠ 0)]
      exact hh)
  rw [mul_assoc (4+4*(7+1:ℝ)),mul_div_cancel₀ _ (by norm_num : (7:ℝ)+1 ≠ 0)] at hv
  norm_num at hv
  exact hv
end SharpV9
