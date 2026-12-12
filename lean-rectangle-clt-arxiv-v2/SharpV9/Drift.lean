import SharpV9.Average

/-! A second independent-copy identity, this time for the scalar
product of the masked sum with a vector field. -/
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

def driftChange (q : ℝ) (W : Vector p → ℝ → Faces p) :=
  rowDelta q 0 0 (fun _ _ => 0) W

theorem driftChange_continuous {W : Vector p → ℝ → Faces p} {C : ℝ}
    (hw : GoodRows W C) (q : ℝ) :
    Continuous (fun r : Vector p × ℝ × Vector p => driftChange q W r.1 r.2.1 r.2.2) :=
  row_continuous (U:=fun _ _ => 0) continuous_const hw _ _ _

def driftTerm (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (W : Vector p → ℝ → Faces p) (q : ℝ) (i : Fin n) (m : Kane.Cube n) :=
  ∫ r, copied μ ξ m i (driftChange q W) r ∂μ.prod unitShift

theorem driftTerm_eq (h : BoundedIndependentHypotheses μ ξ δ)
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C)
    (q : ℝ) (i : Fin n) (m : Kane.Cube n) :
    driftTerm μ ξ W q i m =
      centeredRow q 0 0 (fun _ => 0) (rowMean μ ξ W) i m := by
  have hh := rowDelta_copy h (U:=fun _ _ _ => 0) continuous_const hw 0 q 0 0 i m
    (M:=0) (fun _ _ => by simp)
  rw [driftTerm,integral_prod_symm _ (copied_integrable h m i
    (F:=driftChange q W) (driftChange_continuous hw q))]
  simp only [maskMean,integral_zero] at hh
  exact hh.symm

def driftMean (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (W : Vector p → ℝ → Faces p) (m : Kane.Cube n) :=
  ∫ r, rowSlope W (maskObservationSum ξ m r.1) r.2 (maskObservationSum ξ m r.1) ∂μ.prod unitShift

theorem driftMean_split (h : BoundedIndependentHypotheses μ ξ δ)
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C) (m : Kane.Cube n) :
    driftMean μ ξ W m = ∑ i, if m i then rowMean μ ξ W i m else 0 := by
  let R := fun (i : Fin n) (q : Ω × ℝ) =>
    if m i then rowSlope W (maskObservationSum ξ m q.1) q.2 (ξ i q.1) else 0
  have hi (i : Fin n) : Integrable (R i) (μ.prod unitShift) := by
    cases he : m i
    · simp only [R,he,Bool.false_eq_true,ite_false]; exact integrable_zero _ _ _
    · simp only [R,he,ite_true]; exact slope_integrable h hw i m
  unfold driftMean
  simp_rw [slope_mask]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  cases he : m i <;> simp [R,he,rowMean]

theorem drift_copy (h : BoundedIndependentHypotheses μ ξ δ)
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C) (q : ℝ) :
    (∑ m, Kane.maskWeight q m * driftMean μ ξ W m) =
      ∑ i, ∑ m, Kane.maskWeight q m * driftTerm μ ξ W q i m := by
  simp_rw [driftMean_split h hw,driftTerm_eq h hw]
  simpa only [mul_zero,zero_add,Finset.sum_const_zero] using
    regroup q 0 0 (fun _ => 0) (fun _ => 0) (rowMean μ ξ W) (disabled_zero h hw)

end SharpV9
