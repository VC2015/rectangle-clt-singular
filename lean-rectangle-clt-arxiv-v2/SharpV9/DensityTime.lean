import SharpV9.Moving

/-! Differentiate the face density with respect to the Gaussian scale.
A multiple of the Gaussian maximum is an integrable majorant. The
chain rule gives the time derivative for t>0. -/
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

open Matrix FaceSmoother Filter Topology

theorem signs_smul (a : ℝ) (z : Vector p) : signs (a • z) = a • signs z := by
  funext i
  cases hi : i.2 <;> simp [signs, normalDot,hi]

theorem signs_norm (z : Vector p) : ‖signs z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  cases hi : i.2 <;> simpa only [signs,normalDot,hi,ite_true,Bool.false_eq_true,ite_false,norm_neg]
    using norm_le_pi_norm z i.1

theorem action_both (ℓ : ℝ) (i : Face p) :
    Continuous (fun r : Faces p × Faces p => weightAction ℓ r.1 r.2 i) := by
  have h := (logistic_continuous (p:=p) ℓ).comp (continuous_fst (Y:=Faces p))
  have hh := (weight_continuous ℓ i).comp (continuous_fst (Y:=Faces p))
  simp only [Function.comp_def] at h hh
  have hm : Continuous (fun r : Faces p × Faces p => meanShift ℓ r.1 r.2) := by
    unfold meanShift share
    apply continuous_finset_sum
    intro j _
    exact ((((continuous_apply j).comp continuous_fst).div_const _).rexp.mul h).mul
      ((continuous_apply j).comp continuous_snd)
  unfold weightAction
  exact (hh.mul (((continuous_apply i).comp continuous_snd).sub
    (continuous_const.mul hm))).div_const _

theorem density_amplitude (A : Matrix (Fin p) (Fin p) ℝ) {ℓ : ℝ}
    (hl : 0 < ℓ) (x : Faces p) (i : Face p) (r : ℝ) :
    HasDerivAt (fun u => ∫ z, weight ℓ (scoreLine x (signs z) u) i ∂gaussianLaw A)
      (∫ z, weightAction ℓ (scoreLine x (signs z) r) (signs z) i ∂gaussianLaw A) r := by
  have hc (u : ℝ) : Continuous (fun z : Vector p => scoreLine x (signs z) u) :=
    continuous_const.add (continuous_const.smul signs_continuous)
  have hm (u : ℝ) : Continuous (fun z : Vector p => weight ℓ (scoreLine x (signs z) u) i) :=
    (weight_continuous ℓ i).comp (hc u)
  have hi : Integrable (fun z => weight ℓ (scoreLine x (signs z) r) i) (gaussianLaw A) := by
    apply (integrable_const (1/ℓ)).mono' (hm r).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (weight_bounds hl _ _).1]
    exact (weight_bounds hl _ _).2
  have hb (z : Vector p) (u : ℝ) :
      ‖weightAction ℓ (scoreLine x (signs z) u) (signs z) i‖ ≤ 1/ℓ*(3*‖z‖/ℓ) := by
    apply (weightAction_norm hl _ _ i).trans
    gcongr
    exact signs_norm z
  have hd (z : Vector p) (u : ℝ) :
      HasDerivAt (fun s => weight ℓ (scoreLine x (signs z) s) i)
        (weightAction ℓ (scoreLine x (signs z) u) (signs z) i) u := by
    apply weight_deriv (x:=fun s => scoreLine x (signs z) s)
    intro j
    simpa only [add_zero] using scoreLine_deriv x (signs z) 0 u j
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u z => weight ℓ (scoreLine x (signs z) u) i)
    (F':=fun u z => weightAction ℓ (scoreLine x (signs z) u) (signs z) i)
    (x₀:=r) (bound:=fun z => 1/ℓ*(3*‖z‖/ℓ)) zero_lt_one
    (Eventually.of_forall fun u => (hm u).aestronglyMeasurable) hi
    ((action_both ℓ i).comp ((hc r).prodMk signs_continuous)).aestronglyMeasurable
    (ae_of_all _ fun z u _ => hb z u)
    ((((gaussianLaw_integrable_norm A).const_mul 3).div_const ℓ).const_mul (1/ℓ))
    (ae_of_all _ fun z u _ => hd z u)).2

def densityTime (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (x : Faces p) : Faces p :=
  fun i => deriv (fun r => faceDensity ℓ (noise A r) x i) t

theorem density_time (A : Matrix (Fin p) (Fin p) ℝ) {ℓ t : ℝ}
    (hl : 0 < ℓ) (ht : 0 < t) (x : Faces p) (i : Face p) :
    HasDerivAt (fun r => faceDensity ℓ (noise A r) x i) (densityTime A ℓ t x i) t := by
  have he : DifferentiableAt ℝ (fun r => faceDensity ℓ (noise A r) x i) t := by
    simp_rw [faceDensity_scaled,signs_smul]
    exact ((density_amplitude A hl x i (Real.sqrt t)).comp t
      (Real.hasDerivAt_sqrt ht.ne')).differentiableAt
  exact he.hasDerivAt

theorem moving_density (A : Matrix (Fin p) (Fin p) ℝ) {ℓ t : ℝ}
    (hl : 0 < ℓ) (ht : 0 < t) {y : ℝ → Faces p} {v : Faces p}
    (hy : HasDerivAt y v t) (i : Face p) :
    HasDerivAt (fun r => faceDensity ℓ (noise A r) (y r) i)
      (densityTime A ℓ t (y t) i + (faceHessian ℓ (noise A t) (y t) *ᵥ v) i) t := by
  rw [faceHessian_action _ hl]
  apply moving_curve (F:=fun r x => faceDensity ℓ (noise A r) x i)
    (D:=fun r x => hessianAction ℓ (noise A r) x v i)
    (C:=1/ℓ*(3/ℓ)) hy (fun r x u => density_deriv _ hl x v u i) _ _
    (density_time A hl ht _ _)
  · exact noise_continuous A (weightAction_continuous ℓ v i) (fun x => weightAction_norm hl x v i)
  · intro r
    apply line_Lipschitz _ (fun x w => hessianAction ℓ (noise A r) x w i)
      (fun x w u => density_deriv _ hl x w u i)
    intro x w
    rw [← faceHessian_action _ hl,Real.norm_eq_abs]
    apply (hessian_bound _ hl x w i).trans
    apply (mul_le_mul_of_nonneg_right (faceDensity_bounds _ hl x i).2 (by positivity)).trans
    exact le_of_eq (by ring)
end SharpV9
