import SharpV9.ResponseDrift

/-! We transfer the unperturbed curvature bounds through the fixed point.
At no stage do we require a choice of quadratic forms measurable in time. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

universe u

theorem local_of_curvature (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β t δ ε : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hs : |l| ≤ s.bandwidth/1024) (hδ : 144*δ ≤ |l|/64)
    (he : 6*δ ≤ ε*s.bandwidth) (he' : ε ≤ 1/3)
    {Q : Faces p → Matrix (Face p) (Face p) ℝ}
    (hc : CurvatureData s.bandwidth ε (noise A t) Q) :
    LocalBounds s A hb ht hd t δ (|l|/64) := by
  let ν := noise A t
  let Y := solvedAt A s.bandwidth_pos hb ht hd t
  let K := curvatureForm s.bandwidth ν Q
  have hl := s.bandwidth_pos
  have hy : Continuous Y := (solve_lipschitz (perturb_lipschitz ν hl hb ht hd)).continuous
  have dist (x y : Faces p) (h : ‖y-x‖ ≤ 4*δ) : ‖Y y-Y x‖ ≤ 6*δ :=
    solution_distance ν hl hb ht hd h
  refine ⟨fun x => K (Y x),?_,fun x v => energy_pos ν hl (hc.energy (Y x)) v,hδ,?_,?_⟩
  · intro i j
    have hh := (fullAt_continuous s A hb ht hd t i j).const_smul (2:ℝ)
    exact hh.sub ((hc.continuous i j).comp hy)
  · intro x y v hxy
    have h1 := (dist x y hxy).trans he
    have h2 : ‖Y x-Y y‖ ≤ ε*s.bandwidth := by rw [norm_sub_rev]; exact h1
    have h3 : ‖Y y-Y x‖ ≤ s.bandwidth/3 := h1.trans (by
      linarith only [mul_le_mul_of_nonneg_right he' hl.le])
    apply (response_compare ν hl ht hd hs h3 (hc.energy _) (hc.energy _)
      (fun w => (hc.stable _ _ h2 w).1) (fun w => (hc.stable _ _ h1 w).1)
      (base_change ν hc h1) v).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [dist x y hxy])
      (energy_pos ν hl (hc.energy _) _)
  · intro x y v hxy
    let w := response s.bandwidth τ l ν (Y y) *ᵥ v
    have hh : HasDerivAt (fun r => Y (scoreLine y v r)) w 0 := solve_deriv ν hl hb ht hd y v
    have hq := hc.deriv _ _ hh
    rw [show scoreLine y v 0 = y by simp [scoreLine]] at hq
    refine ⟨(Q (Y y) *ᵥ w) ⬝ᵥ v,?_,q_response ν hl ht hd hs hc ((dist x y hxy).trans he) v⟩
    apply HasDerivAt.sum
    intro i _
    exact (hasDerivAt_pi.mp hq i).mul_const (v i)

def CurvatureTarget : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/3 ∧ ∀ {p : ℕ}, 1 ≤ p →
    ∀ (A : Matrix (Fin p) (Fin p) ℝ), (∀ j, (A*A.transpose) j j = 1) →
    ∀ {ℓ t : ℝ}, 0 < ℓ → t ∈ Ioo (0:ℝ) (1/2) →
    ∃ Q, CurvatureData ℓ ε (noise A t) Q

theorem spatial_of_curvature : CurvatureTarget → SpatialTarget := by
  rintro ⟨ε,hε,he,hc⟩
  let B := 10000000 + 6/ε
  have hB : 10000000 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,1/1024,by linarith,by norm_num,by norm_num,?_⟩
  intro p hp s A hu β τ l t δ hb ht hd hδ hBδ hl hm
  obtain ⟨Q,hQ⟩ := hc hp A hu s.bandwidth_pos hm
  have h1 : 6*δ ≤ ε*s.bandwidth := by
    have h2 : 6/ε ≤ B := le_add_of_nonneg_left (by norm_num)
    have h3 := (mul_le_mul_of_nonneg_right h2 hδ.le).trans hBδ
    rw [div_mul_eq_mul_div,div_le_iff₀ hε,mul_comm s.bandwidth] at h3
    exact h3
  exact local_of_curvature s A hb ht hd (by linarith only [hl])
    (by linarith only [hl,hBδ,hδ,mul_le_mul_of_nonneg_right hB hδ.le]) h1 he hQ

theorem H1_of_curvature : CurvatureTarget → H1Target.{u} :=
  fun h => H1_of_spatial (spatial_of_curvature h)

theorem unrestricted_of_curvature : CurvatureTarget → UnrestrictedCLT.{u} :=
  fun h => unrestricted_of_spatial (spatial_of_curvature h)
end SharpV9
