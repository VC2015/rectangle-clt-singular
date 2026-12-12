import SharpV9.Inverse

/-! To differentiate the fixed point, evaluate its defining map at the
linear approximation. The residual is smaller than the increment by
a factor tending to zero. The contraction estimate transfers this
fact to the solution, with constant 3/2. -/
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

open Filter Topology Asymptotics Matrix
open scoped NNReal

theorem linearize_solve {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    (x v w : Faces p)
    (hd : HasDerivAt (fun h => f (scoreLine (solve hf x) w h)) (w-v) 0) :
    HasDerivAt (fun h => solve hf (scoreLine x v h)) w 0 := by
  have h0 (z u : Faces p) : scoreLine z u 0 = z := by simp [scoreLine]
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
  simp only [zero_add,h0] at hd ⊢
  apply IsBigO.trans_isLittleO _ hd
  apply isBigO_of_le' _ (c:=3/2)
  intro h
  let y := solve hf x
  let z := scoreLine y w h
  have he : solve hf (scoreLine x v h) - solve hf x - h • w =
      solve hf (scoreLine x v h) - z := by
    dsimp only [z,y,scoreLine]
    abel
  have hr : update f (scoreLine x v h) z - z = f z - f y - h • (w-v) := by
    change x + h • v + f z - (y + h • w) = _
    have hxy : x = y - f y := (eq_sub_of_add_eq (solve_eq hf x).symm)
    rw [hxy,smul_sub]
    abel
  have hb := (contraction hf (scoreLine x v h)).dist_fixedPoint_le z
  rw [dist_comm,dist_comm z,dist_eq_norm,dist_eq_norm,hr] at hb
  rw [he]
  change ‖ContractingWith.fixedPoint _ (contraction hf (scoreLine x v h)) - z‖ ≤
    3/2*‖f z - f y - h • (w-v)‖
  apply hb.trans
  norm_num
  exact le_of_eq (by ring)

theorem perturb_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (l : ℝ)
    (y w : Faces p) (i : Face p) :
    HasDerivAt (fun h => perturb ℓ β τ l ν (scoreLine y w h) i)
      (l * (faceHessian ℓ ν y *ᵥ w) i / ridgeDiag ℓ τ ν y i) 0 := by
  have he : scoreLine y w 0 = y := by simp [scoreLine]
  have hd := density_deriv ν hl y w 0 i
  rw [he] at hd
  have hp : 0 < faceDensity ℓ ν y i + τ := diag_pos ν hl ht y i
  have h := ((hd.add_const τ).const_mul β).log
    (by rw [he]; exact (mul_pos hb hp).ne')
  convert h.const_mul l using 1
  dsimp
  rw [he,faceHessian_action ν hl,ridgeDiag]
  field_simp
  ring

theorem response_linearization (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (y v : Faces p) :
    let w := response ℓ τ l ν y *ᵥ v
    HasDerivAt (fun h => perturb ℓ β τ l ν (scoreLine y w h)) (w-v) 0 := by
  let w := response ℓ τ l ν y *ᵥ v
  have he : systemMatrix ℓ τ l ν y *ᵥ w = diagonal (ridgeDiag ℓ τ ν y) *ᵥ v := by
    unfold w
    rw [mulVec_mulVec,response_eq ν hl ht hd]
  apply hasDerivAt_pi.mpr
  intro i
  have e := congrFun he i
  rw [systemMatrix, sub_mulVec,smul_mulVec_assoc,Pi.sub_apply,mulVec_diagonal,
      Pi.smul_apply,smul_eq_mul,mulVec_diagonal] at e
  have hr : (w-v) i = l * (faceHessian ℓ ν y *ᵥ w) i / ridgeDiag ℓ τ ν y i := by
    rw [Pi.sub_apply,eq_div_iff (diag_pos ν hl ht y i).ne']
    linarith only [e]
  have hi := perturb_deriv ν hl hb ht l y w i
  rw [← hr] at hi
  exact hi

theorem solve_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (x v : Faces p) :
    let hf := perturb_lipschitz ν hl hb ht hd
    HasDerivAt (fun h => solve hf (scoreLine x v h))
      (response ℓ τ l ν (solve hf x) *ᵥ v) 0 :=
  linearize_solve (perturb_lipschitz ν hl hb ht hd) x v _
    (response_linearization ν hl hb ht hd _ v)
end SharpV9
