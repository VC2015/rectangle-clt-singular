import SharpV9.ResponseShift

/-! The difference of the regularized diagonal inverses is absorbed by
the two Fisher forms. The perturbation need not be differentiated again. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem inverse_error (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) {x y : Faces p} (hxy : ‖y-x‖ ≤ ℓ/3)
    (w u : Faces p) :
    let H := faceHessian ℓ ν
    let D := ridgeDiag ℓ τ ν
    |l*∑ i, (H x *ᵥ w) i * (H y *ᵥ u) i * ((D y i)⁻¹-(D x i)⁻¹)| ≤
      ‖y-x‖ * (quad (fullMatrix ℓ ν x) w + quad (fullMatrix ℓ ν y) u) := by
  intro H D
  let ε := 6*(‖y-x‖/ℓ)
  have he : 0 ≤ ε := by unfold ε; positivity
  have hd' : |l| * ε ≤ ‖y-x‖ := by
    apply (mul_le_mul_of_nonneg_right hd he).trans
    unfold ε
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hl.le (norm_nonneg (y-x))]
  have hp (z : Faces p) (i : Face p) : faceDensity ℓ ν z i ≤ D z i := le_add_of_nonneg_right ht.le
  have h1 i := density_relative ν hl ht hxy i
  have h2 i := density_relative ν hl ht (x:=x) (y:=y) (by rw [norm_sub_rev]; exact hxy) i
  simp_rw [norm_sub_rev x y] at h2
  rw [abs_mul,full_quad ν hl,full_quad ν hl,←Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg l)).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let X := (H x *ᵥ w) i
  let Y := (H y *ᵥ u) i
  have hh := reciprocal_pair (diag_pos ν hl ht y i) (diag_pos ν hl ht x i) he (h1 i) (h2 i) Y X
  rw [mul_comm Y X,add_comm (Y^2 / _)] at hh
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg l)).trans
  rw [←mul_assoc]
  apply mul_le_mul hd' _ (add_nonneg (div_nonneg (sq_nonneg _) (diag_pos ν hl ht x i).le)
    (div_nonneg (sq_nonneg _) (diag_pos ν hl ht y i).le)) (norm_nonneg _)
  exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (density_strict ν hl x i) (hp x i))
    (div_le_div_of_nonneg_left (sq_nonneg _) (density_strict ν hl y i) (hp y i))

theorem response_compare (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (hs : |l| ≤ ℓ/1024)
    {x y : Faces p} (hxy : ‖y-x‖ ≤ ℓ/3)
    {K M : Matrix (Face p) (Face p) ℝ} (hk : EnergyBounds ℓ ν x K) (hm : EnergyBounds ℓ ν y M)
    (hkm : ∀ w, quad K w ≤ 2*quad M w) (hmk : ∀ w, quad M w ≤ 2*quad K w)
    (hh : ∀ w u, |w ⬝ᵥ ((faceHessian ℓ ν y - faceHessian ℓ ν x) *ᵥ u)| ≤
      ‖y-x‖ * (quad K w + quad K u)) (v : Faces p) :
    |quad (faceHessian ℓ ν y * response ℓ τ l ν y) v -
      quad (faceHessian ℓ ν x * response ℓ τ l ν x) v| ≤ 24*‖y-x‖ * quad K v := by
  let w := response ℓ τ l ν x *ᵥ v
  let u := response ℓ τ l ν y *ᵥ v
  have hw : quad K w ≤ 3*quad K v := (response_energy ν hl ht hd hs hk v).1
  have hu : quad M u ≤ 3*quad M v := (response_energy ν hl ht hd hs hm v).1
  rw [resolvent_difference ν hl ht hd x y v]
  apply ((abs_add_le _ _).trans (add_le_add (hh w u) (inverse_error ν hl ht hd hxy w u))).trans
  rw [←mul_add,mul_assoc, mul_left_comm (24:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [hw,hu,hkm u,hmk v,(hk w).1,(hm u).1]
end SharpV9
