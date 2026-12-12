import SharpV9.LocalDrift

/-! The signed covariance is used here with no separation assumption.
We sum over ordered pairs and divide by two. The nearly opposite
directions enter only through the sum of the two coordinates of v. -/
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

def corr (A : Matrix (Fin p) (Fin p) ℝ) := factor A * (factor A).transpose

def pairD (ℓ : ℝ) (ν : Measure (Faces p)) (y : Faces p) (i j : Face p) :=
  if i = j then 0 else -faceHessian ℓ ν y i j

theorem pairD_formula (ℓ : ℝ) (ν : Measure (Faces p))
    (y : Faces p) {i j : Face p} (hne : i ≠ j) :
    pairD ℓ ν y i j =
      ∫ z, 2 * weight ℓ (y+z) i * share ℓ (y+z) j / ℓ ∂ν := by
  rw [pairD,if_neg hne]
  simp only [faceHessian,Matrix.of_apply,hessianAction,←integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  rw [weight_single,if_neg hne]
  ring

theorem pairD_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (ν : Measure (Faces p))
    (y : Faces p) (i j : Face p) : 0 ≤ pairD ℓ ν y i j := by
  by_cases he : i = j
  · simp [pairD,he]
  rw [pairD_formula _ _ _ he]
  apply integral_nonneg
  intro z
  have h := (weight_bounds hl (y+z) i).1
  have h1 := (logistic_bounds ℓ (y+z)).1
  unfold share
  positivity

theorem pairD_total {ℓ : ℝ} (hl : 0 < ℓ) (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (y : Faces p) :
    (∑ i, ∑ j, pairD ℓ ν y i j) ≤ totalDensity ℓ ν y * (3/ℓ) := by
  rw [totalDensity,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (hessian_row ν hl y i)
  apply Finset.sum_le_sum
  intro j _
  unfold pairD
  split
  · exact abs_nonneg _
  · exact neg_le_abs _

theorem corr_symm (A : Matrix (Fin p) (Fin p) ℝ) (i j : Face p) :
    corr A j i = corr A i j := by
  simp only [corr,Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem corr_bounds (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, corr A j j = 1) (i j : Face p) :
    -1 ≤ corr A i j ∧ corr A i j ≤ 1 := by
  have h (a : ℝ) : 0 ≤ corr A i i + 2*a*corr A i j + a^2*corr A j j := by
    simp only [corr,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro k _
    linarith only [sq_nonneg (factor A i k + a*factor A j k)]
  constructor <;> linarith only [h 1,h (-1),hA i,hA j]

def covDrift (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (y v : Faces p) :=
  ∑ i, v i * (faceHessian ℓ (noise A t) y * corr A) i i

def pairDrift (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (y v : Faces p) :=
  (∑ i, ∑ j, (v i + v j) * ((1-corr A i j) * pairD ℓ (noise A t) y i j))/2

theorem drift_identity (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i, corr A i i = 1) (ℓ t : ℝ) (y v : Faces p) :
    (∑ i, totalGradient ℓ (noise A t) y i * v i) =
      covDrift A ℓ t y v - pairDrift A ℓ t y v := by
  let H := faceHessian ℓ (noise A t) y
  let W (i j) := (1-corr A i j)*pairD ℓ (noise A t) y i j
  have hs (i j) : H j i = H i j := congrArg (fun M => M i j)
    (faceHessian_symm ℓ (noise A t) y).eq
  have hw (i j) : W i j = (corr A i j-1)*H i j := by
    unfold W pairD
    split
    · subst j; rw [hA]; ring
    · unfold H; ring
  have hsym (i j) : W j i = W i j := by rw [hw,hw,hs,corr_symm A i j]
  have hp : pairDrift A ℓ t y v = ∑ i, ∑ j, v i*W i j := by
    have he : (∑ i, ∑ j, v j*W i j) = ∑ i, ∑ j, v i*W i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]
    change (∑ i, ∑ j, (v i+v j)*W i j)/2 = _
    simp only [add_mul,Finset.sum_add_distrib]
    rw [he]
    ring
  rw [hp,covDrift,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [totalGradient,Finset.sum_mul,Matrix.mul_apply,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change H j i*v i = v i*(H i j*corr A j i)-v i*W i j
  rw [hs i j,hw,corr_symm A i j]
  ring
end SharpV9
