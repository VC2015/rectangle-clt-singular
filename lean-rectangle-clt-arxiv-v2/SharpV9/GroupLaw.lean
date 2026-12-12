import SharpV9.Shell

/-! Conditional bounds are used in product form. Independence of the two
masked group totals gives the required iterated expectation for any test
depending on those totals. -/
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

open ProbabilityTheory

def groupTotal (p : ℕ) (g : Fin n → Bool) (b : Bool) :=
  sumVector (groupRows p g b)

theorem group_total_measurable (g : Fin n → Bool) (b : Bool) :
    Measurable (groupTotal p g b) := by
  unfold groupTotal sumVector
  apply Finset.measurable_sum
  intro i _
  change Measurable (fun a : Fin n → Vector p => if g i = b then a i else 0)
  by_cases hi : g i = b
  · simp only [groupRows,restrictRows,hi,if_true]
    exact measurable_pi_apply i
  · simp only [groupRows,restrictRows,hi,if_false]
    exact measurable_const

theorem group_total_sum (g : Fin n → Bool) (b : Bool) (a : Fin n → Vector p) :
    groupTotal p g b a + groupTotal p g (!b) a = arraySum a := by
  unfold groupTotal sumVector arraySum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> cases he : g i <;> simp [groupRows, restrictRows, he]

theorem group_total_subtype (g : Fin n → Bool) (b : Bool) (a : Fin n → Vector p) :
    groupTotal p g b a =
      ∑ i : ↥(Finset.univ.filter fun i => g i = b), a i := by
  let S := Finset.univ.filter fun i => g i = b
  change _ = ∑ i ∈ S.attach, a i.val
  rw [Finset.sum_attach S a]
  simp only [groupTotal,sumVector,groupRows,restrictRows,S,Finset.sum_filter]

theorem groups_independent (h : BoundedIndependentHypotheses μ ξ δ)
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    IndepFun (groupTotal p g b) (groupTotal p g (!b)) (bernoulliArrayLaw μ ξ t) := by
  let S := Finset.univ.filter fun i => g i = b
  let T := Finset.univ.filter fun i => g i = !b
  have hst : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    cases b <;> simp_all
  have hth := h.thinned t ht.1 (by linarith [ht.2])
  have hi := hth.independent.indepFun_finset S T hst hth.measurable
  have hs : Measurable (fun a : ↥S → Vector p => ∑ i, a i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply _
  have ht' : Measurable (fun a : ↥T → Vector p => ∑ i, a i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply _
  rw [show groupTotal p g b = (fun a : ↥S → Vector p => ∑ i, a i) ∘
      (fun a : Fin n → Vector p => fun i : ↥S => a i) from funext (group_total_subtype g b),
    show groupTotal p g (!b) = (fun a : ↥T → Vector p => ∑ i, a i) ∘
      (fun a : Fin n → Vector p => fun i : ↥T => a i) from funext (group_total_subtype g (!b))]
  exact hi.comp hs ht'

def groupLaw (μ : Measure Ω) (ξ : Fin n → Ω → Vector p) (t : ℝ)
    (g : Fin n → Bool) (b : Bool) :=
  (bernoulliArrayLaw μ ξ t).map (groupTotal p g b)

theorem group_probability (h : BoundedIndependentHypotheses μ ξ δ)
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    IsProbabilityMeasure (groupLaw μ ξ t g b) := by
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 (by linarith [ht.2])
  exact isProbabilityMeasure_map (group_total_measurable g b).aemeasurable

theorem group_pair_law (h : BoundedIndependentHypotheses μ ξ δ)
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (bernoulliArrayLaw μ ξ t).map (fun a => (groupTotal p g b a,groupTotal p g (!b) a)) =
      (groupLaw μ ξ t g b).prod (groupLaw μ ξ t g (!b)) := by
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 (by linarith [ht.2])
  exact (indepFun_iff_map_prod_eq_prod_map_map (group_total_measurable g b).aemeasurable
    (group_total_measurable g (!b)).aemeasurable).mp (groups_independent h g b ht)

theorem closedShell_measurable (s : FaceSmoother p) (w : ℝ) :
    MeasurableSet (closedShell s w) := by
  have hm (i : Face p) : Measurable (s.faceScore i) := by
    unfold FaceSmoother.faceScore FaceSmoother.normalDot
    split_ifs <;> fun_prop
  unfold closedShell
  simp only [setOf_and, setOf_forall,setOf_exists]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm i) measurable_const
  · apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.inter _ (measurableSet_le measurable_const (hm i))
    by_cases hi : i ∈ s.faces <;> simp [hi]

def shellFactor (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (A : Matrix (Fin p) (Fin p) ℝ) :=
  36*intrinsicBoundaryConstant*intrinsicBoundaryCoefficient μ ξ A

theorem fixed_group_shell (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) (b : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (A : Matrix (Fin p) (Fin p) ℝ) (s : FaceSmoother p)
    (x : Vector p) {w : ℝ} (hw : 0 < w) :
    (groupLaw μ ξ t g (!b)).real {y | x+y ∈ closedShell s w} ≤
      shellFactor μ ξ A * (w+δ) := by
  have he : {y | x+y ∈ closedShell s w} = closedShell (relocate s x) w := by
    have hscore (y : Vector p) (f : Face p) :
        s.faceScore f (x+y) = (relocate s x).faceScore f y := by
      simp only [FaceSmoother.faceScore, FaceSmoother.normalDot_add,relocate]
      ring
    ext y
    simp only [closedShell, mem_setOf_eq, hscore]
    rfl
  rw [he,groupLaw,Measure.real,Measure.map_apply (group_total_measurable _ _) (closedShell_measurable _ _)]
  exact group_shell h hp hg (!b) ht A (relocate s x) hw
end SharpV9
