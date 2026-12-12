import SharpV9.BaseCurvature

/-! The derivative of the composed drift has one response factor. The
energy bound absorbs the deviation of that factor from the identity. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem q_abs (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    {ε : ℝ} {Q : Faces p → Matrix (Face p) (Face p) ℝ} (hc : CurvatureData ℓ ε ν Q)
    (x v : Faces p) : |quad (Q x) v| ≤ quad (curvatureForm ℓ ν Q x) v := by
  have hi : 0 ≤ quad (fullMatrix ℓ ν x) v := by
    rw [full_quad ν hl]
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (density_strict ν hl x i).le
  have he := (hc.energy x v).1
  have hq := curvature_quad ν ℓ Q x v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem q_response (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (hl : 0 < ℓ) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) (hs : |l| ≤ ℓ/1024)
    {ε : ℝ} {Q : Faces p → Matrix (Face p) (Face p) ℝ} (hc : CurvatureData ℓ ε ν Q)
    {x y : Faces p} (hxy : ‖y-x‖ ≤ ε*ℓ) (v : Faces p) :
    (Q y *ᵥ (response ℓ τ l ν y *ᵥ v)) ⬝ᵥ v ≤
      2*quad (fullMatrix ℓ ν x) v - quad (curvatureForm ℓ ν Q x) v/2 := by
  let w := response ℓ τ l ν y *ᵥ v
  let K := curvatureForm ℓ ν Q
  have he : 16384*quad (K y) (w-v) ≤ quad (K y) v :=
    (response_energy ν hl ht hd hs (hc.energy y) v).2
  have hb := polar_bound (H:=Q y) (K:=K y) (C:=1) (hc.symm y)
    (fun z => by rw [one_mul]; exact q_abs ν hl hc y z) v ((128:ℝ) • (w-v))
  have h1 : quad (K y) ((128:ℝ) • (w-v)) = 16384*quad (K y) (w-v) := by
    simp only [quad,mulVec_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1,mulVec_smul,dotProduct_smul,smul_eq_mul,mulVec_sub,dotProduct_sub,
    dotProduct_comm v (Q y *ᵥ w),dotProduct_comm v (Q y *ᵥ v)] at hb
  change |128*((Q y *ᵥ w) ⬝ᵥ v - quad (Q y) v)| ≤ _ at hb
  have h2 : quad (K y) v ≤ 2*quad (K x) v := (hc.stable x y hxy v).1
  have h3 : quad (Q y) v - quad (Q x) v ≤ quad (K x) v/4 :=
    (abs_le.mp (hc.stable x y hxy v).2).2
  have h4 : quad (K x) v = 2*quad (fullMatrix ℓ ν x) v - quad (Q x) v :=
    curvature_quad ν ℓ Q x v
  change (Q y *ᵥ w) ⬝ᵥ v ≤ 2*quad (fullMatrix ℓ ν x) v - quad (K x) v/2
  have h5 : 0 ≤ quad (K x) v := energy_pos ν hl (hc.energy x) v
  linarith only [he,(abs_le.mp hb).2,h2,h3,h4,h5]

theorem solution_distance (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {β δ : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    {x y : Faces p} (hxy : ‖y-x‖ ≤ 4*δ) :
    let Y := solve (perturb_lipschitz ν hl hb ht hd)
    ‖Y y - Y x‖ ≤ 6*δ := by
  have hh := (solve_lipschitz (perturb_lipschitz ν hl hb ht hd)).dist_le_mul y x
  rw [dist_eq_norm,dist_eq_norm] at hh
  norm_num at hh
  exact hh.trans (by linarith)
end SharpV9
