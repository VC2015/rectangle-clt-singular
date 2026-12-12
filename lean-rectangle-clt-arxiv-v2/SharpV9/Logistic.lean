import SharpV9.Window

/-! Express the full-face logistic smoother, now evaluated on the
2p scores themselves, using the public independent exponentials. -/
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

def mass (ℓ : ℝ) (y : Faces p) := 1 + ∑ i, Real.exp (y i / ℓ)
def logistic (ℓ : ℝ) (y : Faces p) := 1 / mass ℓ y
def weight (ℓ : ℝ) (y : Faces p) (i : Face p) :=
  Real.exp (y i / ℓ) * logistic ℓ y ^ 2 / ℓ
def rateSum (ℓ : ℝ) (y : Faces p) := logistic ℓ y * (1 - logistic ℓ y) / ℓ

theorem mass_pos (ℓ : ℝ) (y : Faces p) : 0 < mass ℓ y := by unfold mass; positivity

theorem logistic_bounds (ℓ : ℝ) (y : Faces p) :
    0 < logistic ℓ y ∧ logistic ℓ y ≤ 1 := by
  unfold logistic
  exact ⟨one_div_pos.mpr (mass_pos ℓ y), (div_le_iff₀ (mass_pos ℓ y)).mpr
    (by rw [one_mul,mass]; exact le_add_of_nonneg_right (by positivity))⟩

theorem weight_sum (ℓ : ℝ) (y : Faces p) : ∑ i, weight ℓ y i = rateSum ℓ y := by
  have hp := (mass_pos ℓ y).ne'
  have he : ∑ i, Real.exp (y i / ℓ) = mass ℓ y - 1 := by simp [mass]
  simp only [weight, ← Finset.sum_div, ← Finset.sum_mul, he, rateSum, logistic]
  congr 1
  field_simp
  ring_nf
  simp

theorem weight_bounds {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) (i : Face p) :
    0 < weight ℓ y i ∧ weight ℓ y i ≤ 1 / ℓ := by
  have h := logistic_bounds ℓ y
  have hpos (j : Face p) : 0 < weight ℓ y j := by unfold weight; have := h.1; positivity
  refine ⟨hpos i, (Finset.single_le_sum (f:=weight ℓ y)
    (fun j _ => (hpos j).le) (Finset.mem_univ i)).trans ?_⟩
  rw [weight_sum,rateSum]
  exact div_le_div_of_nonneg_right (by nlinarith [h.2,sq_nonneg (logistic ℓ y)]) hl.le

theorem logistic_continuous (ℓ : ℝ) : Continuous (logistic (p:=p) ℓ) := by
  exact continuous_const.div (show Continuous (mass (p:=p) ℓ) by unfold mass; fun_prop)
    (fun x => (mass_pos ℓ x).ne')

theorem weight_continuous (ℓ : ℝ) (i : Face p) :
    Continuous (fun y => weight ℓ y i) := by
  have h := logistic_continuous (p:=p) ℓ
  unfold weight
  fun_prop

def model {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) : FaceSmoother p where
  faces := Finset.univ
  bandwidth := ℓ
  bandwidth_pos := hl
  offsets i := -y i

theorem model_F {ℓ : ℝ} (hl : 0 < ℓ) (y : Faces p) :
    (model hl y).F 0 = logistic ℓ y := by
  simp [F, FaceWeights.F, FaceWeights.T, weights, faceScore, normalDot, model, logistic, mass]

def cutoff (ℓ : ℝ) (e : ℝ × Faces p) : Faces p :=
  fun i => ℓ * Real.log (e.2 i / e.1)

def lowerEvent (ℓ : ℝ) (z : Faces p) (a : ℝ) : Set (Faces p × (ℝ × Faces p)) :=
  {r | ∀ i, r.1 i + z i ≤ cutoff ℓ r.2 i + a}

theorem lower_measurable (ℓ : ℝ) (z : Faces p) (a : ℝ) :
    MeasurableSet (lowerEvent ℓ z a) := by
  simp only [lowerEvent,setOf_forall,cutoff]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_le <;> fun_prop

theorem shift_probability_faces {ℓ : ℝ} (hl : 0 < ℓ) (y z : Faces p) (a : ℝ) :
    ((model hl (y+z)).shiftOffsets a).F 0 =
      (exponentialRectangleLaw p).real {e | (y,e) ∈ lowerEvent ℓ z a} := by
  rw [F_eq_exponential_probability]
  apply measureReal_congr
  filter_upwards [exponentialRectangleLaw_ae_pos p] with e he
  apply propext
  change e ∈ ((model hl (y+z)).shiftOffsets a).exponentialEvent 0 ↔ (y,e) ∈ lowerEvent ℓ z a
  rw [exponentialEvent_iff_randomRectangle_Inside _ _ _ he.1 he.2]
  simp only [Inside,randomRectangle,faceScore,normalDot,Pi.zero_apply,neg_zero,ite_self,
    shiftOffsets,model,Finset.mem_univ,forall_const,Pi.add_apply,lowerEvent,mem_setOf_eq,cutoff]
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith

end SharpV9
