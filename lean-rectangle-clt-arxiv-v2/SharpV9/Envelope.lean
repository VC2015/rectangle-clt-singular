import SharpV9.Curve

/-! The envelope cancellation does not require a formula for the
derivative of each face density along the moving point. It only needs
these derivatives to exist. We first prove it for arbitrary curves. -/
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

open Filter Topology Matrix

theorem ent_along {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ)
    {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t) {r d : ℝ} (hd : HasDerivAt u d r) :
    HasDerivAt (fun t => ent β τ (u t)) (Real.log (β*(u r+τ))*d) r := by
  have he (t) : ent β τ (u t) =
      (u t + τ)*Real.log (β*(u t+τ)) - u t - τ*Real.log (β*τ) := by
    have h := ent_formula hb ht (hu t)
    have hp : 0 < u t + τ := add_pos_of_nonneg_of_pos (hu t) ht
    unfold remainder at h
    rw [Real.log_div hp.ne' ht.ne',Real.log_mul hb.ne' hp.ne'] at h
    rw [Real.log_mul hb.ne' hp.ne',Real.log_mul hb.ne' ht.ne']
    linarith only [h]
  have hp : 0 < u r + τ := add_pos_of_nonneg_of_pos (hu r) ht
  have hl := ((hd.add_const τ).const_mul β).log (mul_pos hb hp).ne'
  simp_rw [he]
  convert (((hd.add_const τ).mul hl).sub hd).sub_const (τ*Real.log (β*τ)) using 1
  dsimp
  field_simp
  ring

theorem envelope_identity {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ)
    {ν : ℝ → Measure (Faces p)} [∀ t, IsProbabilityMeasure (ν t)]
    {x y : ℝ → Faces p} {v w : Faces p} {r a : ℝ}
    (hx : HasDerivAt x v r) (hy : HasDerivAt y w r)
    (he : y r = x r + perturb ℓ β τ l (ν r) (y r))
    (hu : HasDerivAt (fun t => test ℓ (ν t) (y t))
      (a + gradValue ℓ (ν r) (y r) w) r)
    (hp : ∀ i, DifferentiableAt ℝ (fun t => faceDensity ℓ (ν t) (y t) i) r) :
    HasDerivAt (fun t => pertTest ℓ β τ l (ν t) (x t) (y t))
      (a + gradValue ℓ (ν r) (y r) v) r := by
  let P (t : ℝ) (i : Face p) := faceDensity ℓ (ν t) (y t) i
  let A (i : Face p) (t : ℝ) :=
    P t i * (x t i - y t i) + l * ent β τ (P t i)
  have hA (i : Face p) : HasDerivAt (A i) (P r i * (v i-w i)) r := by
    let d := deriv (fun t => P t i) r
    have hd : HasDerivAt (fun t => P t i) d r := (hp i).hasDerivAt
    have hn (t) : 0 ≤ P t i := (faceDensity_bounds _ hl _ _).1
    have hxy := (hasDerivAt_pi.mp hx i).sub (hasDerivAt_pi.mp hy i)
    have h := (hd.mul hxy).add ((ent_along hb ht hn hd).const_mul l)
    have hi : x r i - y r i = -(l*Real.log (β*(P r i+τ))) := by
      have e := congrFun he i
      change y r i = x r i + l * Real.log (β*(P r i+τ)) at e
      linarith
    convert h using 1
    dsimp only
    rw [hi]
    ring
  have hsum : HasDerivAt (fun t => ∑ i, A i t) (∑ i, P r i * (v i-w i)) r :=
    HasDerivAt.sum (fun i _ => hA i)
  have eq (t) : pertTest ℓ β τ l (ν t) (x t) (y t) =
      test ℓ (ν t) (y t) + ∑ i, A i t := by
    simp only [pertTest,A,P,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]
  simp_rw [eq]
  convert hu.add hsum using 1
  simp only [P,mul_sub,Finset.sum_sub_distrib,gradValue]
  ring

def solutionTest (ℓ β τ l : ℝ) (ν : Measure (Faces p))
    (hf : LipschitzWith (1/3) (perturb ℓ β τ l ν)) (x : Faces p) :=
  pertTest ℓ β τ l ν x (solve hf x)

theorem solutionTest_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (x v : Faces p) :
    let hf := perturb_lipschitz ν hl hb ht hd
    HasDerivAt (fun h => solutionTest ℓ β τ l ν hf (scoreLine x v h))
      (gradValue ℓ ν (solve hf x) v) 0 := by
  let hf := perturb_lipschitz ν hl hb ht hd
  have hx : HasDerivAt (scoreLine x v) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [add_zero] using scoreLine_deriv x v 0 0 i
  let y := fun h => solve hf (scoreLine x v h)
  have hy : HasDerivAt y (response ℓ τ l ν (solve hf x) *ᵥ v) 0 :=
    solve_deriv ν hl hb ht hd x v
  have h := envelope_identity hl hb ht (ν:=fun _ => ν) (a:=0) hx hy (solve_eq hf _)
    (by rw [zero_add]; exact test_curve ν hl hy)
    (fun i => (density_curve ν hl hy i).differentiableAt)
  have he : y 0 = solve hf x := by simp [y,scoreLine]
  rw [zero_add,he] at h
  exact h

theorem solutionGradient_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (x v : Faces p) :
    let hf := perturb_lipschitz ν hl hb ht hd
    let y := solve hf x
    HasDerivAt (fun h => faceDensity ℓ ν (solve hf (scoreLine x v h)))
      ((faceHessian ℓ ν y * response ℓ τ l ν y) *ᵥ v) 0 := by
  let hf := perturb_lipschitz ν hl hb ht hd
  have hy := solve_deriv ν hl hb ht hd x v
  apply hasDerivAt_pi.mpr
  intro i
  have h := density_curve ν hl hy i
  rw [show scoreLine x v 0 = x by simp [scoreLine],mulVec_mulVec] at h
  exact h
end SharpV9
