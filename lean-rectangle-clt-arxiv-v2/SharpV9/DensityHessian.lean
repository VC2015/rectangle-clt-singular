import SharpV9.FaceSecond

/-! Symmetry makes the Hessian of the total density a contraction of the
same third derivative that controls local changes in the path Hessian. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

def densityHessian (ℓ : ℝ) (ν : Measure (Faces p)) (x : Faces p) :
    Matrix (Face p) (Face p) ℝ :=
  Matrix.of fun i => faceSecond ℓ ν x 1 (Pi.single i 1)

theorem dot_face (u : Faces p) (i : Face p) : u ⬝ᵥ Pi.single i 1 = u i := by
  simp [dotProduct,Pi.single_apply]

theorem density_action (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) :
    densityHessian ℓ ν x *ᵥ v = faceSecond ℓ ν x 1 v := by
  funext i
  change faceSecond ℓ ν x 1 (Pi.single i 1) ⬝ᵥ v = _
  rw [third_swap ν hl,dot_face]

theorem density_symm (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x : Faces p) : (densityHessian ℓ ν x).IsSymm := by
  apply Matrix.ext
  intro i j
  simpa only [densityHessian,Matrix.transpose_apply,Matrix.of_apply,dot_face] using
    third_swap ν hl x 1 (Pi.single j 1) (Pi.single i 1)

theorem density_quad (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) :
    quad (densityHessian ℓ ν x) v = ∑ i, faceSecond ℓ ν x v v i := by
  change (densityHessian ℓ ν x *ᵥ v) ⬝ᵥ v = _
  rw [density_action ν hl,faceSecond_symm,third_swap ν hl]
  simp [dotProduct]

theorem density_matrix_cont (A : Matrix (Fin p) (Fin p) ℝ) (hl : 0 < ℓ)
    (t : ℝ) (i j : Face p) :
    Continuous (fun x => densityHessian ℓ (noise A t) x i j) := by
  let v : Faces p := Pi.single i 1
  have hh := noise_continuous A (weightSecond_cont ℓ 1 v j)
    (fun x => weightSecond_bound hl x 1 v j)
  exact freeze_time (fun t x => densityHessian ℓ (noise A t) x i j) hh t

theorem gradient_one (ν : Measure (Faces p)) (ℓ : ℝ) (x : Faces p) :
    totalGradient ℓ ν x = faceHessian ℓ ν x *ᵥ 1 := by
  funext i
  simp only [totalGradient,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
  exact Finset.sum_congr rfl fun j _ => (faceHessian_symm ℓ ν x).apply _ _

theorem gradient_curve (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (c : ℝ → Faces p) (v : Faces p) (hc : HasDerivAt c v 0) :
    HasDerivAt (fun t => totalGradient ℓ ν (c t)) (densityHessian ℓ ν (c 0) *ᵥ v) 0 := by
  simp_rw [gradient_one,density_action ν hl]
  exact hasDerivAt_pi.mpr fun i => hessian_curve ν hl hc 1 i

def weightedCurvature (ℓ : ℝ) (ν : Measure (Faces p)) (x v : Faces p) (i : Face p) :=
  ((faceHessian ℓ ν x *ᵥ v) i)^2 / faceDensity ℓ ν x i - faceSecond ℓ ν x v v i

def Kform (ℓ : ℝ) (ν : Measure (Faces p)) := curvatureForm ℓ ν (densityHessian ℓ ν)

theorem Kformula (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) :
    quad (Kform ℓ ν x) v = quad (fullMatrix ℓ ν x) v + ∑ i, weightedCurvature ℓ ν x v i := by
  unfold Kform weightedCurvature
  rw [curvature_quad,density_quad ν hl,Finset.sum_sub_distrib,full_quad ν hl]
  ring

theorem third_from_log_concavity (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x z v : Faces p) (hc : ∀ i, 0 ≤ weightedCurvature ℓ ν x v i) :
    ∃ a, HasDerivAt (fun r => quad (faceHessian ℓ ν (scoreLine x z r)) v) a 0 ∧
      |a| ≤ ‖z‖ * quad (Kform ℓ ν x) v := by
  refine ⟨_,third_line ν hl x v z v,?_⟩
  rw [third_swap ν hl,Kformula ν hl,full_quad ν hl,←Finset.sum_add_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm]
  apply mul_le_mul _ _ (abs_nonneg _) (norm_nonneg z)
  · exact norm_le_pi_norm z i
  · have ha := hc i
    have hn := div_nonneg (sq_nonneg ((faceHessian ℓ ν x *ᵥ v) i)) (density_strict ν hl x i).le
    unfold weightedCurvature at *
    exact abs_le.mpr ⟨by linarith only [hn], by linarith only [ha]⟩
end SharpV9
