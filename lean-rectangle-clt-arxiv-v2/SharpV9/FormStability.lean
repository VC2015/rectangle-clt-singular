import SharpV9.ScoreVariation

/-! A score can vanish at the initial point. Its squared change is paid
by the initial curvature, so no lower bound on a score is needed. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

theorem fisher_scalar {a b P R F : ℝ} (hp : 0 < P) (hf : 0 ≤ F)
    (hr : R ≤ 101/100 * P) (hr' : P ≤ 101/100 * R)
    (hs : P*(b-a)^2 ≤ F/1000000) :
    |R*b^2 - P*a^2| ≤ (P*a^2+F)/8 := by
  have ha := mul_nonneg hp.le (sq_nonneg a)
  have hh := mul_nonneg hp.le (sq_nonneg (a-20*(b-a)))
  have hh' := mul_nonneg hp.le (sq_nonneg (a+20*(b-a)))
  exact abs_le.mpr ⟨by linarith only [hh',ha,hf,hs,mul_le_mul_of_nonneg_right hr' (sq_nonneg b)],
    by linarith only [hh,ha,hf,hs,mul_le_mul_of_nonneg_right hr (sq_nonneg b)]⟩

theorem full_scores (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v : Faces p) :
    quad (fullMatrix ℓ ν x) v = ∑ i, faceDensity ℓ ν x i * (faceScoreD ℓ ν x v i)^2 := by
  rw [full_quad ν hl]
  apply Finset.sum_congr rfl
  intro i _
  unfold faceScoreD
  have hh := density_strict ν hl x i
  field_simp
  ring

theorem fisher_change (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (hc : FaceControl ℓ ν) {x y : Faces p} (hxy : ‖y-x‖ ≤ ℓ/10000) (v : Faces p) :
    |quad (fullMatrix ℓ ν y) v - quad (fullMatrix ℓ ν x) v| ≤ quad (Kform ℓ ν x) v / 8 := by
  rw [Kformula ν hl,full_scores ν hl,full_scores ν hl,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => fisher_scalar (density_strict ν hl x i) (hc.1 x v i)
    (close_density ν hl hxy i) (close_density ν hl (by rw [norm_sub_rev]; exact hxy) i)
    (score_change ν hl hc hxy v i)

theorem forms_stable (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (hc : FaceControl ℓ ν) {x y : Faces p} (hxy : ‖y-x‖ ≤ ℓ/10000) (v : Faces p) :
    quad (Kform ℓ ν y) v ≤ 2*quad (Kform ℓ ν x) v ∧
    |quad (densityHessian ℓ ν y) v - quad (densityHessian ℓ ν x) v| ≤
      quad (Kform ℓ ν x) v/4 := by
  let I := fun z => quad (fullMatrix ℓ ν z) v
  let F := fun z => ∑ i, weightedCurvature ℓ ν z v i
  let K := fun z => quad (Kform ℓ ν z) v
  let Q := fun z => quad (densityHessian ℓ ν z) v
  have hi : 0 ≤ I x := by
    unfold I
    rw [full_scores ν hl]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (density_strict ν hl x i).le (sq_nonneg _)
  have hf : 0 ≤ F x := Finset.sum_nonneg fun i _ => hc.1 x v i
  have h1 : F y ≤ 9/8 * F x := by
    unfold F
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hc.2 x y hxy v i
  have h2 : F x ≤ 9/8 * F y := by
    unfold F
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hc.2 y x (by rw [norm_sub_rev]; exact hxy) v i
  have hk (z) : K z = I z + F z := Kformula ν hl z v
  have hq (z) : K z = 2*I z - Q z := curvature_quad ν ℓ _ z v
  have he : |I y-I x| ≤ K x / 8 := fisher_change ν hl hc hxy v
  change K y ≤ 2*K x ∧ |Q y-Q x| ≤ K x/4
  constructor
  · linarith only [hi,hf,h1,hk x,hk y,(abs_le.mp he).2]
  · apply abs_le.mpr
    constructor <;> linarith only [hi,hf,h1,h2,hk x,hk y,hq x,hq y,(abs_le.mp he).1,(abs_le.mp he).2]

/-- The full mixed face sum in (H.4). Put the score and curvature on
two copies of the face set before applying Cauchy–Schwarz. -/
theorem mixed_face_sum (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x v w : Faces p) (hc : ∀ u i, 0 ≤ weightedCurvature ℓ ν x u i) :
    ∑ i, |faceSecond ℓ ν x v w i| ≤
      Real.sqrt (quad (Kform ℓ ν x) v * quad (Kform ℓ ν x) w) := by
  let H := faceHessian ℓ ν x
  let d := faceDensity ℓ ν x
  let A := fun (u : Faces p) i => ((H *ᵥ u) i)^2 / d i
  let C := fun u => weightedCurvature ℓ ν x u
  let E := fun u => Sum.elim (A u) (C u)
  have ha (u : Faces p) (i : Face p) : 0 ≤ A u i :=
    div_nonneg (sq_nonneg _) (density_strict ν hl x i).le
  have he (u : Faces p) (i : Face p ⊕ Face p) : 0 ≤ E u i := by
    cases i with
    | inl j => exact ha u j
    | inr j => exact hc u j
  have hk (u : Faces p) : quad (Kform ℓ ν x) u = ∑ i, E u i := by
    rw [Kformula ν hl,full_quad ν hl,Fintype.sum_sum_type]
    rfl
  rw [hk,hk,Real.sqrt_mul (Finset.sum_nonneg fun i _ => he v i)]
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le Finset.univ (he v) (he w))
  rw [Fintype.sum_sum_type,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let b := (H *ᵥ v) i * (H *ᵥ w) i / d i
  let c := mixedCurv ℓ ν x v w i
  have hb : |b| ≤ Real.sqrt (A v i) * Real.sqrt (A w i) := by
    rw [←Real.sqrt_mul (ha v i)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    unfold b A
    exact le_of_eq (by ring)
  have hm : |c| ≤ Real.sqrt (C v i) * Real.sqrt (C w i) := by
    rw [←Real.sqrt_mul (hc v i)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact mixed_bound ν hl x v w i fun u => hc u i
  have hid : faceSecond ℓ ν x v w i = b - c := (sub_sub_cancel b _).symm
  rw [hid]
  exact (abs_sub b c).trans (add_le_add hb hm)

/-- The derivative estimate in (H.4) uses the diagonal of the mixed bound. -/
theorem third_of_mixed_sum (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (hl : 0 < ℓ)
    (x z v : Faces p) (hc : ∀ u i, 0 ≤ weightedCurvature ℓ ν x u i) :
    ∃ a, HasDerivAt (fun r => quad (faceHessian ℓ ν (scoreLine x z r)) v) a 0 ∧
      |a| ≤ ‖z‖ * quad (Kform ℓ ν x) v := by
  have hk : 0 ≤ quad (Kform ℓ ν x) v := by
    rw [Kformula ν hl,full_quad ν hl]
    exact add_nonneg (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (density_strict ν hl x i).le) (Finset.sum_nonneg fun i _ => hc v i)
  have h := mixed_face_sum ν hl x v v hc
  rw [Real.sqrt_mul_self hk] at h
  refine ⟨_,third_line ν hl x v z v,?_⟩
  rw [third_swap ν hl]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (norm_nonneg z))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (abs_nonneg _)

theorem curvature_data (A : Matrix (Fin p) (Fin p) ℝ) (hl : 0 < ℓ) (t : ℝ)
    (hc : FaceControl ℓ (noise A t)) :
    CurvatureData ℓ (1/10000) (noise A t) (densityHessian ℓ (noise A t)) where
  continuous := density_matrix_cont A hl t
  symm := density_symm _ hl
  deriv := gradient_curve _ hl
  energy x v := by
    refine ⟨?_,K_upper _ hl _ _⟩
    change _ ≤ quad (Kform _ _ x) v
    rw [Kformula _ hl]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc.1 x v i)
  third x z v := third_of_mixed_sum _ hl x z v (hc.1 x)
  stable x y hxy v := forms_stable _ hl hc (x:=x) (y:=y) (by linarith) v
end SharpV9
