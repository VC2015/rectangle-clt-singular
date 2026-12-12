import SharpV9.DensityTime

/-! A moving contraction can be differentiated by testing the same
linear approximation as in the spatial argument. The forcing now
includes the time derivative of each face density. -/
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

open Matrix Filter Topology Asymptotics
open scoped NNReal

theorem moving_contraction {f : ℝ → Faces p → Faces p}
    (hf : ∀ t, LipschitzWith (1/3) (f t)) {x : ℝ → Faces p} {t : ℝ}
    {v w : Faces p} (hx : HasDerivAt x v t)
    (hd : HasDerivAt (fun r => f r (scoreLine (solve (hf t) (x t)) w (r-t))) (w-v) t) :
    HasDerivAt (fun r => solve (hf r) (x r)) w t := by
  let y := solve (hf t) (x t)
  let z := fun r => scoreLine y w (r-t)
  have hz : HasDerivAt z w t := by
    unfold z scoreLine
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const w).const_add y
  have hr : HasDerivAt (fun r => x r + f r (z r) - z r) 0 t := by
    convert (hx.add hd).sub hz using 1
    abel
  have he : z t = y := by simp [z,scoreLine]
  have hzero : x t + f t (z t) - z t = 0 := by
    rw [he]
    exact sub_eq_zero.mpr (solve_eq (hf t) (x t)).symm
  rw [hasDerivAt_iff_isLittleO] at hr ⊢
  simp only [hzero,smul_zero,sub_zero] at hr
  apply IsBigO.trans_isLittleO _ hr
  apply isBigO_of_le' _ (c:=3/2)
  intro r
  have heq : solve (hf r) (x r) - y - (r-t) • w = solve (hf r) (x r) - z r := by
    unfold z scoreLine
    abel
  change ‖solve (hf r) (x r) - y - (r-t) • w‖ ≤ 3/2*‖x r + f r (z r) - z r‖
  rw [heq]
  have hb := (contraction (hf r) (x r)).dist_fixedPoint_le (z r)
  rw [dist_comm,dist_comm (z r),dist_eq_norm,dist_eq_norm] at hb
  apply hb.trans
  unfold update
  norm_num
  exact le_of_eq (by ring)

def timeResponse (A : Matrix (Fin p) (Fin p) ℝ) (ℓ τ l t : ℝ) (y v : Faces p) :=
  (systemMatrix ℓ τ l (noise A t) y)⁻¹ *ᵥ
    (diagonal (ridgeDiag ℓ τ (noise A t) y) *ᵥ v + l • densityTime A ℓ t y)

theorem response_time_eq (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ τ l t : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (y v : Faces p) (i : Face p) :
    let w := timeResponse A ℓ τ l t y v
    (w-v) i = l * (densityTime A ℓ t y i + (faceHessian ℓ (noise A t) y *ᵥ w) i) /
      ridgeDiag ℓ τ (noise A t) y i := by
  let w := timeResponse A ℓ τ l t y v
  have he : systemMatrix ℓ τ l (noise A t) y *ᵥ w =
      diagonal (ridgeDiag ℓ τ (noise A t) y) *ᵥ v + l • densityTime A ℓ t y := by
    unfold w timeResponse
    rw [mulVec_mulVec,mul_nonsing_inv _ (system_unit _ hl ht hd y),one_mulVec]
  have e := congrFun he i
  simp only [systemMatrix,sub_mulVec,smul_mulVec_assoc,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,mulVec_diagonal] at e
  dsimp only
  rw [Pi.sub_apply,eq_div_iff (diag_pos _ hl ht y i).ne']
  change (w i-v i) * _ = l * (_ + (faceHessian ℓ (noise A t) y *ᵥ w) i)
  linarith only [e]

theorem moving_solution (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l t : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (hp : 0 < t) {x : ℝ → Faces p} {v : Faces p} (hx : HasDerivAt x v t) :
    let Y := fun r => solve (perturb_lipschitz (noise A r) hl hb ht hd) (x r)
    HasDerivAt Y (timeResponse A ℓ τ l t (Y t) v) t := by
  let y := solve (perturb_lipschitz (noise A t) hl hb ht hd) (x t)
  let w := timeResponse A ℓ τ l t y v
  let z := fun r => scoreLine y w (r-t)
  have he : z t = y := by simp [z,scoreLine]
  have hz : HasDerivAt z w t := by
    unfold z scoreLine
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const w).const_add y
  apply moving_contraction (f:=fun r => perturb ℓ β τ l (noise A r))
    (fun r => perturb_lipschitz _ hl hb ht hd) hx
  apply hasDerivAt_pi.mpr
  intro i
  have h := moving_density A hl hp hz i
  rw [he] at h
  have hd' : 0 < faceDensity ℓ (noise A t) y i + τ := diag_pos _ hl ht y i
  have hlog := (((h.add_const τ).const_mul β).log
    (by rw [he]; exact (mul_pos hb hd').ne')).const_mul l
  change HasDerivAt (fun r => perturb ℓ β τ l (noise A r) (z r) i) ((w-v) i) t
  have e := response_time_eq A hl ht hd (t:=t) y v i
  change (w-v) i = l * (_ + (faceHessian ℓ (noise A t) y *ᵥ w) i) / _ at e
  rw [e]
  convert hlog using 1
  dsimp
  rw [he,ridgeDiag]
  field_simp
  ring

def heatValue (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (y : Faces p) :=
  (factor A*(factor A).transpose * faceHessian ℓ (noise A t) y).trace/2

theorem pathKernel_deriv (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l t : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (hp : 0 < t) {x : ℝ → Faces p} {v : Faces p} (hx : HasDerivAt x v t) :
    let y := solve (perturb_lipschitz (noise A t) hl hb ht hd) (x t)
    HasDerivAt (fun r => pathKernel A hl hb ht hd r (x r))
      (heatValue A ℓ t y + gradValue ℓ (noise A t) y v) t := by
  have hy := moving_solution A hl hb ht hd hp hx
  exact envelope_identity hl hb ht (ν:=noise A) hx hy (solve_eq _ _)
    (moving_test A hl hp hy) (fun i => (moving_density A hl hp hy i).differentiableAt)
end SharpV9
