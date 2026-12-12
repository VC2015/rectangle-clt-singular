import SharpV9.CurvatureCS

/-! Along a short line the derivative of a score is a mixed log-curvature.
The mean value theorem compares it with the curvature at the starting point. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def FaceControl (ℓ : ℝ) (ν : Measure (Faces p)) : Prop :=
  (∀ x v i, 0 ≤ weightedCurvature ℓ ν x v i) ∧
  ∀ x y, ‖y-x‖ ≤ ℓ/10000 → ∀ v i,
    weightedCurvature ℓ ν y v i ≤ 9/8 * weightedCurvature ℓ ν x v i

theorem close_density (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    {x y : Faces p} (hxy : ‖y-x‖ ≤ ℓ/10000) (i : Face p) :
    faceDensity ℓ ν y i ≤ 101/100 * faceDensity ℓ ν x i := by
  apply (density_translate ν hl y x i).trans
  apply mul_le_mul_of_nonneg_right _ (density_strict ν hl x i).le
  have he : 3*(‖y-x‖/ℓ) ≤ 3/10000 := by
    rw [←mul_div_assoc,div_le_iff₀ hl]
    linarith
  have hp : 0 ≤ 3*(‖y-x‖/ℓ) := by positivity
  have hh := (abs_le.mp (Real.abs_exp_sub_one_le
    (show |3*(‖y-x‖/ℓ)| ≤ 1 by rw [abs_of_nonneg hp]; linarith))).2
  rw [abs_of_nonneg hp] at hh
  linarith

theorem score_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w : Faces p) (i : Face p) (t : ℝ) :
    HasDerivAt (fun r => faceScoreD ℓ ν (scoreLine x w r) v i)
      (-(mixedCurv ℓ ν (scoreLine x w t) v w i) / faceDensity ℓ ν (scoreLine x w t) i) t := by
  have hh := density_deriv ν hl x w t i
  rw [←faceHessian_action ν hl] at hh
  have hp := density_strict ν hl (scoreLine x w t) i
  convert (hessian_line ν hl x v w t i).div hh hp.ne' using 1
  unfold mixedCurv
  field_simp
  ring

theorem score_change (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (hc : FaceControl ℓ ν) {x y : Faces p} (hxy : ‖y-x‖ ≤ ℓ/10000) (v : Faces p) (i : Face p) :
    faceDensity ℓ ν x i * (faceScoreD ℓ ν y v i - faceScoreD ℓ ν x v i)^2 ≤
      weightedCurvature ℓ ν x v i / 1000000 := by
  let w := y-x
  let f (r : ℝ) := faceScoreD ℓ ν (scoreLine x w r) v i
  let g (r : ℝ) := -(mixedCurv ℓ ν (scoreLine x w r) v w i) / faceDensity ℓ ν (scoreLine x w r) i
  have hd (r) : HasDerivAt f (g r) r := score_deriv ν hl x v w i r
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  let z := scoreLine x w r
  have hz : ‖z-x‖ ≤ ℓ/10000 := by
    unfold z scoreLine
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg w) hr.2.le).trans hxy
  have hf : faceScoreD ℓ ν y v i-faceScoreD ℓ ν x v i =
      -mixedCurv ℓ ν z v w i / faceDensity ℓ ν z i := by
    simpa only [f,g,z,w,scoreLine,zero_smul,one_smul,add_zero,add_sub_cancel,sub_zero,div_one] using he.symm
  have h1 := mixed_bound ν hl z v w i (fun u => hc.1 z u i)
  have h2 := hc.2 x z hz v i
  have h3 := curvature_sup ν hl z w i
  have h4 : ‖w‖/ℓ ≤ 1/10000 := (div_le_iff₀ hl).mpr (by unfold w; linarith)
  have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ ‖w‖/ℓ) h4 2
  have hp := density_strict ν hl z i
  have h6 : weightedCurvature ℓ ν z w i ≤ faceDensity ℓ ν z i * (12*(1/10000)^2) :=
    h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by norm_num)) hp.le)
  have h7 := h1.trans (mul_le_mul h2 h6 (hc.1 _ _ _) (by linarith [hc.1 z v i]))
  have h8 := close_density ν hl (x:=z) (y:=x) (by rw [norm_sub_rev]; exact hz) i
  rw [hf,div_pow,neg_sq,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
  linarith only [mul_le_mul_of_nonneg_left h7 (density_strict ν hl x i).le,
    mul_le_mul_of_nonneg_right h8 (mul_nonneg (hc.1 x v i) hp.le),
    mul_nonneg (hc.1 x v i) (sq_nonneg (faceDensity ℓ ν z i))]
end SharpV9
