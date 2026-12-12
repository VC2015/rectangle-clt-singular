import SharpV9.ShareChange

/-! The unnormalized variational formula has exactly the factor p_i
needed for weightedCurvature. Only the weight and the categorical variance
change with the starting point. The same compact test works at both points. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
variable {p : ℕ} {ℓ τ l : ℝ}

open scoped ContDiff
universe u

def TestCore (p : ℕ) := {f : Vector p → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

def coreGrad (f : TestCore p) (g : Vector p) : Vector p :=
  fun i => fderiv ℝ f.val g (Pi.single i 1)

def corePenalty (f : TestCore p) (g : Vector p) : ℝ :=
  ∑ i, ((coreGrad f g i)^2 +
    ∑ j, (fderiv ℝ (fun z => coreGrad f z i) g (Pi.single j 1))^2)

def tiltIntegrand (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (x v : Faces p)
    (i : Face p) (f : TestCore p) (g : Vector p) :=
  let u := v + Real.sqrt t • (factor A *ᵥ coreGrad f g)
  let y := scoreNoise A t x g
  weight ℓ y i * (2/ℓ^2 * shareCov ℓ y u u + corePenalty f g)

def tiltCost (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (x v : Faces p)
    (i : Face p) (f : TestCore p) :=
  ∫ g, tiltIntegrand A ℓ t x v i f g ∂standardGaussian p

def VariationalTarget : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ (A : Matrix (Fin p) (Fin p) ℝ), (∀ j, (A*A.transpose) j j = 1) →
    ∀ {ℓ t : ℝ}, 0 < ℓ → t ∈ Ioo (0:ℝ) (1/2) → ∀ x v i,
    (∀ f, Integrable (tiltIntegrand A ℓ t x v i f) (standardGaussian p)) ∧
    IsGLB (Set.range (tiltCost A ℓ t x v i)) (weightedCurvature ℓ (noise A t) x v i)

theorem penalty_pos (f : TestCore p) (g : Vector p) : 0 ≤ corePenalty f g :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem tilt_nonneg (A : Matrix (Fin p) (Fin p) ℝ) (hl : 0 < ℓ) (t : ℝ)
    (x v : Faces p) (i : Face p) (f : TestCore p) (g : Vector p) :
    0 ≤ tiltIntegrand A ℓ t x v i f g :=
  mul_nonneg (weight_bounds hl _ _).1.le (add_nonneg (mul_nonneg
    (by positivity : 0 ≤ 2/ℓ^2) (shareCov_nonneg _ _ _)) (penalty_pos f g))

theorem tilt_translate (A : Matrix (Fin p) (Fin p) ℝ) (hl : 0 < ℓ) (t : ℝ)
    (x y v : Faces p) (i : Face p) (f : TestCore p) (g : Vector p) :
    tiltIntegrand A ℓ t y v i f g ≤
      Real.exp (5*(‖y-x‖/ℓ))*tiltIntegrand A ℓ t x v i f g := by
  let z := Real.sqrt t • (factor A *ᵥ g)
  let u := v + Real.sqrt t • (factor A *ᵥ coreGrad f g)
  let r := ‖y-x‖/ℓ
  have h1 := mul_le_mul_of_nonneg_left (variance_translate hl y x z u)
    (show 0 ≤ 2/ℓ^2 by positivity)
  have h2 := le_mul_of_one_le_left (penalty_pos f g) (Real.one_le_exp (by positivity : 0 ≤ 2*r))
  have h3 := mul_le_mul (weight_translate hl y x z i) (add_le_add h1 h2)
    (add_nonneg (mul_nonneg (by positivity) (shareCov_nonneg _ _ _)) (penalty_pos f g))
    (mul_nonneg (Real.exp_pos _).le (weight_bounds hl _ _).1.le)
  apply h3.trans_eq
  change _ = Real.exp (5*r) * (weight ℓ (x+z) i * (2/ℓ^2 * shareCov ℓ (x+z) u u + corePenalty f g))
  rw [show 5*r = 3*r + 2*r by ring,Real.exp_add]
  unfold r
  ring

/-- Equation (H.2) follows by using the same compactly supported test
at the two points, with the mass of the tilted law left in the integral. -/
theorem weighted_translation (h : VariationalTarget) (hp : 1 ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hu : ∀ j, (A*A.transpose) j j = 1)
    {ℓ t : ℝ} (hl : 0 < ℓ) (ht : t ∈ Ioo (0:ℝ) (1/2)) (x y v : Faces p) (i : Face p) :
    let r := ‖y-x‖/ℓ
    let W := fun z => weightedCurvature ℓ (noise A t) z v i
    Real.exp (-(5*r))*W x ≤ W y ∧ W y ≤ Real.exp (5*r)*W x := by
  intro r W
  have hv := h hp A hu hl ht
  have aux (z w : Faces p) : W w ≤ Real.exp (5*(‖w-z‖/ℓ))*W z := by
    apply curvature_transfer (hv z v i).2 (hv w v i).2 (Real.exp_pos _)
    intro f
    unfold tiltCost
    rw [←integral_const_mul]
    exact integral_mono ((hv w v i).1 f) (((hv z v i).1 f).const_mul _)
      (tilt_translate A hl t z w v i f)
  refine ⟨?_,aux x y⟩
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  simpa only [r,norm_sub_rev x y] using aux y x

theorem curvature_of_variational (h : VariationalTarget) : CurvatureTarget := by
  refine ⟨1/10000,by norm_num,by norm_num,?_⟩
  intro p hp A ha ℓ t hl ht
  have hv := h hp A ha hl ht
  refine ⟨_,curvature_data A hl t ⟨fun x v i =>
    curvature_nonneg (hv x v i).2 (fun f => integral_nonneg (tilt_nonneg A hl t x v i f)),?_⟩⟩
  intro x y hxy v i
  have h1 : 5*(‖y-x‖/ℓ) ≤ 5/10000 := by
    rw [←mul_div_assoc,div_le_iff₀ hl]; linarith
  have h2 : Real.exp (5*(‖y-x‖/ℓ)) ≤ 9/8 := by
    have hh : 0 ≤ 5*(‖y-x‖/ℓ) := by positivity
    have he := (abs_le.mp (Real.abs_exp_sub_one_le
      (show |5*(‖y-x‖/ℓ)| ≤ 1 by rw [abs_of_nonneg hh]; linarith))).2
    rw [abs_of_nonneg hh] at he
    linarith
  have hw := (weighted_translation h hp A ha hl ht x y v i).2
  exact hw.trans (mul_le_mul_of_nonneg_right h2
    (curvature_nonneg (hv x v i).2 (fun f => integral_nonneg (tilt_nonneg A hl t x v i f))))

theorem H1_of_variational : VariationalTarget → H1Target.{u} :=
  fun h => H1_of_curvature (curvature_of_variational h)

theorem unrestricted_of_variational : VariationalTarget → UnrestrictedCLT.{u} :=
  fun h => unrestricted_of_curvature (curvature_of_variational h)
end SharpV9
