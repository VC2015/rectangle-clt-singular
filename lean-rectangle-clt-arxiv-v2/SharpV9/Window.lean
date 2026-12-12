import SharpV9.FixedPoint

/-! H.1, Step 6. On a fixed fiber the time spent in a closed window
is at most its length divided by the lower speed. Taking an infimum
avoids any choice of a maximizing face that varies with the shift. -/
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

def unitShift : Measure ℝ := volume.restrict (Icc 0 1)
instance shift_probability_measure : IsProbabilityMeasure unitShift :=
  ⟨by simp [unitShift,Real.volume_Icc]⟩

theorem shift_diameter {S : Set ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ v ∈ S, ∀ u ∈ S, v ≤ u → u-v ≤ r) :
    unitShift.real S ≤ min 1 r := by
  refine le_min ((measureReal_mono (subset_univ S)).trans (by rw [measureReal_univ_eq_one])) ?_
  rw [unitShift,measureReal_restrict_apply' measurableSet_Icc]
  let D := S ∩ Icc (0:ℝ) 1
  by_cases h : D.Nonempty
  · have hb : BddBelow D := ⟨0,fun _ hy => hy.2.1⟩
    have hsub : D ⊆ Icc (sInf D) (sInf D+r) := by
      intro u hu
      refine ⟨csInf_le hb hu,?_⟩
      rw [← sub_le_iff_le_add]
      apply le_csInf h
      intro v hv
      rcases le_total v u with e|e
      · linarith [hd v hv.1 u hu.1 e]
      · linarith
    apply (measureReal_mono hsub (measure_Icc_lt_top.ne)).trans
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  · have he : D = ∅ := not_nonempty_iff_eq_empty.mp h
    change volume.real D ≤ r
    rw [he,measureReal_empty]
    exact hr

def window (a : Faces p) (w : ℝ) : Set (Faces p) :=
  {y | (∀ i, y i - a i ≤ w) ∧ ∃ i, 0 ≤ y i - a i}

theorem window_measurable (a : Faces p) (w : ℝ) : MeasurableSet (window a w) := by
  simp only [window,setOf_and,setOf_forall,setOf_exists]
  exact (MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply i).sub measurable_const) measurable_const).inter
    (MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).sub measurable_const))

theorem time_in_window (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) {B : ℝ} (hB : 0 < B)
    (x : Vector p) (a : Faces p) {w : ℝ} (hw : 0 < w) :
    unitShift.real {v | perturbed s hf B x v ∈ window a w} ≤ min 1 (2*w/B) := by
  apply shift_diameter (by positivity)
  intro v hv u hu hvu
  obtain ⟨i,hi⟩ := hu.2
  rw [le_div_iff₀ hB]
  linarith only [hi,hv.1 i,(common_speed s hf hB x hvu i).1]

def widened (s : FaceSmoother p) (a : Faces p) (R : ℝ) : FaceSmoother p where
  faces := Finset.univ
  bandwidth := s.bandwidth
  bandwidth_pos := s.bandwidth_pos
  offsets i := s.offsets i + a i - R

theorem window_implies_shell (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) {B C : ℝ} (hB : 0 < B)
    (hbd : ∀ y, ‖f y‖ ≤ C*B) (x : Vector p) (a : Faces p) {w v : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (he : perturbed s hf B x v ∈ window a w) :
    x ∈ closedShell (widened s a ((C+1)*B)) (w+2*(C+1)*B) := by
  have hw (i) : (widened s a ((C+1)*B)).faceScore i x =
      s.faceScore i x - a i + (C+1)*B := by
    simp only [widened,faceScore]
    ring
  constructor
  · intro i _
    rw [hw]
    linarith only [he.1 i,(abs_le.mp (perturbed_near s hf hB hbd x hv i)).1]
  · obtain ⟨i,hi⟩ := he.2
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [hw]
    linarith only [hi,(abs_le.mp (perturbed_near s hf hB hbd x hv i)).2]

theorem window_section (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) {B C : ℝ} (hB : 0 < B)
    (hbd : ∀ y, ‖f y‖ ≤ C*B) (x : Vector p) (a : Faces p) {w : ℝ} (hw : 0 < w) :
    unitShift.real {v | perturbed s hf B x v ∈ window a w} ≤
      (closedShell (widened s a ((C+1)*B)) (w+2*(C+1)*B)).indicator
        (fun _ => min 1 (2*w/B)) x := by
  rw [Set.indicator]
  split_ifs with hx
  · exact time_in_window s hf hB x a hw
  · rw [unitShift,measureReal_restrict_apply' measurableSet_Icc]
    have he : {v | perturbed s hf B x v ∈ window a w} ∩ Icc (0:ℝ) 1 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨v,hv⟩
      exact hx (window_implies_shell s hf hB hbd x a hv.2 hv.1)
    rw [he,measureReal_empty]
end SharpV9
