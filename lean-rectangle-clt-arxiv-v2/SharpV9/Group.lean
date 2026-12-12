import SharpV9.Partition
import SharpV9.ShiftReduction

/-! H.1, Step 2. The deterministic split is made once on the original
variance table. It controls both sets of rows at every time t ≤ 1/2. -/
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

def Balanced (μ : Measure Ω) (ξ : Fin n → Ω → Vector p) (g : Fin n → Bool) : Prop :=
  ∀ (j : Fin p) (b : Bool),
    (∑ i, if g i = b then ∫ ω, (ξ i ω j)^2 ∂μ else 0) ∈ Icc (1/3:ℝ) (2/3)

theorem actual_partition (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (hs : δ^2*dimensionLog p ≤ 1/36) : ∃ g, Balanced μ ξ g := by
  let coord (j : Fin (2*p)) : Fin p := ⟨j.val % p, Nat.mod_lt _ hp⟩
  let v := fun (j : Fin (2*p)) (i : Fin n) => ∫ ω, ξ i ω (coord j) ^ 2 ∂μ
  have hv (j i) : v j i ∈ Icc 0 (δ^2) := by
    refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
    have hi := integrable_coordinate_pow_of_bounded h.measurable h.abs_coordinate_le i (coord j) 2
    have he := integral_mono_ae hi (integrable_const (δ^2)) (by
      filter_upwards [h.abs_coordinate_le i (coord j)] with ω hw
      exact sq_le_sq.mpr (hw.trans (le_abs_self _)))
    simpa only [integral_const, measureReal_univ_eq_one,one_smul] using he
  have hsum (j) : ∑ i, v j i = 1 := by
    have hh := hu (coord j)
    rw [h.covariance_sum] at hh
    simpa only [v,pow_two] using hh
  obtain ⟨g,hg⟩ := variance_partition hp v hs hv hsum
  refine ⟨g,fun j b => ?_⟩
  let k : Fin (2*p) := ⟨j.val,by omega⟩
  have hk : coord k = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [v,hk] using hg k b

def restrictRows (g : Fin n → Bool) (b : Bool) (X : Fin n → Ω → Vector p) :=
  fun i ω => if g i = b then X i ω else (0 : Vector p)

omit [IsProbabilityMeasure μ] in
theorem restrict_hyp (h : BoundedIndependentHypotheses μ ξ δ) (g : Fin n → Bool) (b : Bool) :
    BoundedIndependentHypotheses μ (restrictRows g b ξ) δ := by
  refine ⟨?_,?_,?_,?_,h.delta_nonneg⟩
  · intro i
    unfold restrictRows
    split_ifs
    · exact h.measurable _
    · exact measurable_const
  · exact h.independent.comp (fun i (x : Vector p) => if g i = b then x else 0)
      (fun i => by dsimp only; split_ifs <;> first | exact measurable_id | exact measurable_const)
  · intro i j
    by_cases hi : g i = b
    · simp only [restrictRows,hi,if_true,h.centered]
    · simp [restrictRows,hi]
  · intro i
    by_cases hi : g i = b
    · simpa only [restrictRows,hi,if_true] using h.bounded i
    · exact ae_of_all _ fun ω => by simpa [restrictRows,hi] using h.delta_nonneg

def groupRows (p : ℕ) (g : Fin n → Bool) (b : Bool) :=
  restrictRows g b (fun i (a : Fin n → Vector p) => a i)

theorem group_hyp (h : BoundedIndependentHypotheses μ ξ δ) (g : Fin n → Bool)
    (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    BoundedIndependentHypotheses (bernoulliArrayLaw μ ξ t) (groupRows p g b) (2*δ) := by
  have ht1 : t ≤ 1 := by linarith [ht.2]
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 ht1
  exact restrict_hyp (h.thinned t ht.1 ht1) g b

theorem group_variance (h : BoundedIndependentHypotheses μ ξ δ) {g : Fin n → Bool}
    (hg : Balanced μ ξ g) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (j : Fin p) :
    covariance (bernoulliArrayLaw μ ξ t) (sumVector (groupRows p g b)) j j ∈
      Icc (1/6:ℝ) (2/3) := by
  have ht1 : t ≤ 1 := by linarith [ht.2]
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 ht1
  rw [(group_hyp h g b ht).covariance_sum]
  let V := ∑ i, if g i = b then ∫ ω, (ξ i ω j)^2 ∂μ else 0
  have he : (1-t)*V ∈ Icc (1/6:ℝ) (2/3) := by
    have hV : V ∈ Icc (1/3:ℝ) (2/3) := hg j b
    constructor <;> nlinarith [hV.1,hV.2,ht.1,ht.2]
  convert he using 1
  dsimp only [V]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : g i = b
  · have hint := integrable_coordinate_pow_of_bounded h.measurable h.abs_coordinate_le i j 2
    simp only [groupRows, restrictRows, hi,if_true,pow_two]
    exact integral_bernoulliArrayLaw_coordinate_mul μ ξ h.measurable t ht.1 ht1 i j j
      (by simpa only [pow_two] using hint)
  · simp [groupRows,restrictRows,hi]

theorem group_width (h : BoundedIndependentHypotheses μ ξ δ) (g : Fin n → Bool)
    (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (∫ a, ‖sumVector (groupRows p g b) a‖ ∂bernoulliArrayLaw μ ξ t) ≤
      2*∫ ω, ‖sumVector ξ ω‖ ∂μ := by
  have ht1 : t ≤ 1 := by linarith [ht.2]
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 ht1
  have h' := h.thinned t ht.1 ht1
  have hh := integral_norm_maskObservationSum_le h' (fun i => decide (g i = b))
  apply le_trans _ (integral_norm_bernoulliArraySum_le h ht.1 ht1)
  simpa only [groupRows,restrictRows,maskObservationSum,sumVector,arraySum,decide_eq_true_eq] using hh
end SharpV9
