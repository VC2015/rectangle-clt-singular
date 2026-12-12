import SharpV9.ResponseEnergy

/-! The two-point resolvent identity replaces differentiation of a matrix
inverse. The extra term involves a difference of reciprocal densities. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem reciprocal_change {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ ε)
    (hab : a ≤ (1+ε)*b) (hba : b ≤ (1+ε)*a) :
    |a⁻¹-b⁻¹| ≤ ε/a := by
  apply abs_sub_le_iff.mpr
  constructor
  · have h : 1 ≤ ε + a / b := by
      have hh : (1:ℝ) ≤ (1+ε)*(a/b) := by
        rw [←mul_div_assoc,le_div_iff₀ hb]
        linarith
      by_cases hx : 1 ≤ a/b
      · linarith
      · nlinarith
    apply le_of_mul_le_mul_left _ ha
    rw [mul_sub,mul_inv_cancel₀ ha.ne',←div_eq_mul_inv,mul_div_cancel₀ _ ha.ne']
    linarith
  · have h' : b⁻¹ ≤ (1+ε)*a⁻¹ := by
      rw [←one_div,←one_div,←mul_div_assoc,div_le_div_iff₀ hb ha]
      linarith
    rw [div_eq_mul_inv]
    linarith

theorem reciprocal_pair {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ ε)
    (hab : a ≤ (1+ε)*b) (hba : b ≤ (1+ε)*a) (X Y : ℝ) :
    |X*Y*(a⁻¹-b⁻¹)| ≤ ε*(X^2/a+Y^2/b) := by
  have h1 := reciprocal_change ha hb he hab hba
  have h2 := reciprocal_change hb ha he hba hab
  rw [abs_sub_comm] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg X)
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg Y)
  have h5 : |X*Y| ≤ X^2+Y^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|X|-|Y|),sq_abs X,sq_abs Y,sq_nonneg X,sq_nonneg Y]
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)).trans
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [h3,h4]

theorem density_relative (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) {x y : Faces p} (hxy : ‖x-y‖ ≤ ℓ/3) (i : Face p) :
    ridgeDiag ℓ τ ν x i ≤ (1+6*(‖x-y‖/ℓ))*ridgeDiag ℓ τ ν y i := by
  have h0 : 0 ≤ ‖x-y‖/ℓ := by positivity
  have h1 : |3*(‖x-y‖/ℓ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),←mul_div_assoc,div_le_iff₀ hl]
    linarith
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_le h1)).2
  rw [abs_of_nonneg (by positivity : 0 ≤ 3*(‖x-y‖/ℓ))] at h2
  unfold ridgeDiag
  rw [mul_add]
  apply add_le_add
  · exact (density_translate ν hl x y i).trans
      (mul_le_mul_of_nonneg_right (by linarith) (density_strict ν hl y i).le)
  exact le_mul_of_one_le_left ht.le (by linarith)

theorem resolvent_difference (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x y v : Faces p) :
    let H := faceHessian ℓ ν
    let D := ridgeDiag ℓ τ ν
    let J := response ℓ τ l ν
    let w := J x *ᵥ v
    let u := J y *ᵥ v
    quad (H y * J y) v - quad (H x * J x) v =
      w ⬝ᵥ ((H y - H x) *ᵥ u) +
      l*∑ i, (H x *ᵥ w) i * (H y *ᵥ u) i * ((D y i)⁻¹-(D x i)⁻¹) := by
  intro H D J w u
  have h1 (i) : w i-v i = l*(H x *ᵥ w) i / D x i := response_component ν hl ht hd x v i
  have h2 (i) : u i-v i = l*(H y *ᵥ u) i / D y i := response_component ν hl ht hd y v i
  unfold quad
  rw [sub_mulVec,dotProduct_sub,sym_swap (show (H x).IsSymm from faceHessian_symm _ _ _) w u]
  simp only [←mulVec_mulVec,dotProduct,Finset.mul_sum,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (H y *ᵥ u) i * v i - (H x *ᵥ w) i * v i = _
  have a := congrArg (fun r => r * (H y *ᵥ u) i) (h1 i)
  have b := congrArg (fun r => r * (H x *ᵥ w) i) (h2 i)
  simp only [div_eq_mul_inv] at a b
  linarith only [a,b]
end SharpV9
