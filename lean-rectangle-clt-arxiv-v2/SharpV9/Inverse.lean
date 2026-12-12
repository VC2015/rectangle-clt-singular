import SharpV9.Hessian
import SharpV9.Heat

/-! Strict diagonal dominance is a property of the regularized face
system. The Gaussian covariance factor need not be square or invertible. -/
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

theorem row_action {ι : Type} [Fintype ι] (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (hr : ∀ i, ∑ j, |T i j| ≤ d i/3) (v : ι → ℝ) (i : ι) :
    |(T *ᵥ v) i| ≤ d i * (‖v‖/3) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ j, |T i j| * ‖v‖)
  · apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,←Real.norm_eq_abs (v j)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
  rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hr i) (norm_nonneg _)).trans (le_of_eq (by ring))

theorem row_invertible {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T : Matrix ι ι ℝ) (hd : ∀ i, 0 < d i)
    (hr : ∀ i, ∑ j, |T i j| ≤ d i/3) :
    IsUnit (diagonal d-T).det := by
  apply (diagonal d-T).isUnit_iff_isUnit_det.mp
  apply mulVec_injective_iff_isUnit.mp
  intro v w hvw
  have he : diagonal d *ᵥ (v-w) = T *ᵥ (v-w) := by
    rw [← sub_eq_zero, ← sub_mulVec, mulVec_sub, hvw, sub_self]
  have h : ‖v-w‖ ≤ ‖v-w‖/3 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh := row_action d T hr (v-w) i
    rw [← he,mulVec_diagonal,abs_mul,abs_of_pos (hd i)] at hh
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left hh (hd i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v-w)]))

def ridgeDiag (ℓ τ : ℝ) (ν : Measure (Faces p)) (x : Faces p) : Faces p :=
  fun i => faceDensity ℓ ν x i + τ

def systemMatrix (ℓ τ l : ℝ) (ν : Measure (Faces p)) (x : Faces p) :=
  diagonal (ridgeDiag ℓ τ ν x) - l • faceHessian ℓ ν x

def response (ℓ τ l : ℝ) (ν : Measure (Faces p)) (x : Faces p) :=
  (systemMatrix ℓ τ l ν x)⁻¹ * diagonal (ridgeDiag ℓ τ ν x)

theorem diag_pos (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (x : Faces p) (i : Face p) :
    0 < ridgeDiag ℓ τ ν x i :=
  add_pos_of_nonneg_of_pos (faceDensity_bounds ν hl x i).1 ht

theorem system_unit (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ l : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x : Faces p) :
    IsUnit (systemMatrix ℓ τ l ν x).det :=
  row_invertible _ _ (diag_pos ν hl ht x) (scaled_row ν hl ht hd x)

theorem response_eq (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ l : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x : Faces p) :
    systemMatrix ℓ τ l ν x * response ℓ τ l ν x = diagonal (ridgeDiag ℓ τ ν x) :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (system_unit ν hl ht hd x)

theorem response_norm (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ l : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x v : Faces p) :
    ‖response ℓ τ l ν x *ᵥ v - v‖ ≤ ‖v‖/2 := by
  let w := response ℓ τ l ν x *ᵥ v
  let d := ridgeDiag ℓ τ ν x
  let T := l • faceHessian ℓ ν x
  have he : diagonal d *ᵥ (w-v) = T *ᵥ w := by
    have hh : (diagonal d-T) *ᵥ w = diagonal d *ᵥ v := by
      change systemMatrix ℓ τ l ν x *ᵥ (response ℓ τ l ν x *ᵥ v) = _
      rw [mulVec_mulVec,response_eq ν hl ht hd]
    rw [sub_mulVec] at hh
    rw [mulVec_sub]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp hh)
  have hn : ‖w-v‖ ≤ ‖w‖/3 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh := row_action d T (scaled_row ν hl ht hd x) w i
    have hp : 0 < d i := diag_pos ν hl ht x i
    rw [←he,mulVec_diagonal,abs_mul,abs_of_pos hp] at hh
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left hh hp
  change ‖w-v‖ ≤ _
  linarith [norm_sub_norm_le w v]

theorem face_damping {r : ℕ} (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ l σ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (hs : σ*l = |l|) (x : Faces p) (R : Matrix (Face p) (Fin r) ℝ) :
    let H := faceHessian ℓ ν x
    let J := response ℓ τ l ν x
    let N := (diagonal (ridgeDiag ℓ τ ν x))⁻¹
    σ*((R*R.transpose*H).trace/2 - (R*R.transpose*(H*J)).trace/2) ≤
      -|l|/4 * (R*R.transpose*(H*N*H)).trace := by
  have hM := system_unit ν hl ht hd x
  have hN : IsUnit (diagonal (ridgeDiag ℓ τ ν x)).det := by
    simpa only [systemMatrix,zero_smul,sub_zero] using system_unit ν hl ht
      (l:=0) (by rw [abs_zero]; positivity) x
  exact signed_heat R _ _ (systemMatrix ℓ τ l ν x)⁻¹ _ _ l _ σ
    (faceHessian_symm _ _ _) (scaled_row ν hl ht hd x)
    (Matrix.mul_nonsing_inv _ hM) (Matrix.mul_nonsing_inv _ hN)
    (Matrix.nonsing_inv_mul _ hM) (response_eq ν hl ht hd x) rfl hs
end SharpV9
