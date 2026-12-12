import SharpV9.Spatial

/-! For the path Hessian it is enough to compare the responses at two
points. We first estimate the cost of a single response in the curvature form. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem full_quad (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) :
    quad (fullMatrix ℓ ν x) v =
      ∑ i, ((faceHessian ℓ ν x *ᵥ v) i)^2 / faceDensity ℓ ν x i := by
  let H := faceHessian ℓ ν x
  let P := diagonal (faceDensity ℓ ν x)
  change ((H * P⁻¹ * H) *ᵥ v) ⬝ᵥ v = _
  rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_comm,sym_swap (faceHessian_symm ℓ ν x)]
  unfold P
  rw [diag_formula _ (density_strict ν hl x),dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal,div_eq_mul_inv]
  unfold H
  ring

theorem response_component (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x v : Faces p) (i : Face p) :
    let w := response ℓ τ l ν x *ᵥ v
    w i - v i = l*(faceHessian ℓ ν x *ᵥ w) i / ridgeDiag ℓ τ ν x i := by
  intro w
  have he : systemMatrix ℓ τ l ν x *ᵥ w = diagonal (ridgeDiag ℓ τ ν x) *ᵥ v := by
    unfold w
    rw [mulVec_mulVec,response_eq ν hl ht hd]
  have hi := congrFun he i
  rw [systemMatrix,sub_mulVec,Pi.sub_apply,mulVec_diagonal,mulVec_diagonal,
    smul_mulVec_assoc,Pi.smul_apply,smul_eq_mul] at hi
  rw [eq_div_iff (diag_pos ν hl ht x i).ne']
  linarith only [hi]

theorem response_square (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (x v : Faces p) :
    let w := response ℓ τ l ν x *ᵥ v
    ∑ i, faceDensity ℓ ν x i * ((w-v) i)^2 ≤ l^2 * quad (fullMatrix ℓ ν x) w := by
  intro w
  rw [full_quad ν hl,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp := density_strict ν hl x i
  have hr := diag_pos ν hl ht x i
  have hh : faceDensity ℓ ν x i ≤ ridgeDiag ℓ τ ν x i := le_add_of_nonneg_right ht.le
  have hm := pow_le_pow_left₀ hp.le hh 2
  rw [Pi.sub_apply,show w i-v i = l*(faceHessian ℓ ν x *ᵥ w) i / ridgeDiag ℓ τ ν x i
    from response_component ν hl ht hd x v i]
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (pow_pos hr _) hp]
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (l*(faceHessian ℓ ν x *ᵥ w) i))]

theorem quad_sum_le (K : Matrix (Face p) (Face p) ℝ) (hk : ∀ v, 0 ≤ quad K v)
    (v w : Faces p) : quad K (v+w) ≤ 2*quad K v + 2*quad K w := by
  have he : quad K (v+w) + quad K (v-w) = 2*quad K v + 2*quad K w := by
    simp only [quad,mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply,Finset.mul_sum,
      ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith only [he,hk (v-w)]

def EnergyBounds (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p)
    (K : Matrix (Face p) (Face p) ℝ) : Prop :=
  ∀ v, quad (fullMatrix ℓ ν x) v ≤ quad K v ∧
    quad K v ≤ 12/ℓ^2 * ∑ i, faceDensity ℓ ν x i * (v i)^2

theorem energy_pos (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) {x : Faces p} {K : Matrix (Face p) (Face p) ℝ}
    (hK : EnergyBounds ℓ ν x K) (v : Faces p) : 0 ≤ quad K v := by
  apply le_trans _ (hK v).1
  rw [full_quad ν hl]
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (density_strict ν hl x i).le

theorem response_energy (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (hs : |l| ≤ ℓ/1024)
    {x : Faces p} {K : Matrix (Face p) (Face p) ℝ} (hK : EnergyBounds ℓ ν x K)
    (v : Faces p) :
    let w := response ℓ τ l ν x *ᵥ v
    quad K w ≤ 3*quad K v ∧ 16384 * quad K (w-v) ≤ quad K v := by
  intro w
  have h1 : 12/ℓ^2 * l^2 ≤ 1/65536 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (abs_nonneg l) hs 2
    rw [sq_abs] at hh
    linarith only [hh,sq_nonneg ℓ]
  have h2 : quad K (w-v) ≤ 1/65536 * quad K w := by
    apply (hK (w-v)).2.trans
    apply (mul_le_mul_of_nonneg_left (response_square ν hl ht hd x v)
      (by positivity : 0 ≤ 12/ℓ^2)).trans
    rw [←mul_assoc]
    exact mul_le_mul h1 (hK w).1 (by
      rw [full_quad ν hl]
      exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (density_strict ν hl x i).le)
      (by norm_num)
  have h3 := quad_sum_le K (energy_pos ν hl hK) (w-v) v
  rw [sub_add_cancel] at h3
  constructor <;> linarith only [h2,h3,energy_pos ν hl hK v]
end SharpV9
