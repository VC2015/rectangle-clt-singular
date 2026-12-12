import SharpV9.MollifyLaw

/-! The logarithmic derivative of the Lebesgue density includes the Gaussian drift. Dividing the smoothed mass by this density recovers the function in the energy estimate. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

theorem normal_line (j : Fin p) :
    DirDiff j (standardGaussianDensity p) (fun g => standardGaussianDensity p g * (-g j)) := by
  intro g
  let C := ∏ k ∈ Finset.univ.erase j, gaussianPDFReal 0 1 (g k)
  have e (s : ℝ) : standardGaussianDensity p (unitLine g j s) =
      C * gaussianPDFReal 0 1 (g j + s) := by
    unfold standardGaussianDensity
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · apply Finset.prod_congr rfl
      intro k hk
      simp [unitLine, Pi.single_apply,(Finset.mem_erase.mp hk).1]
    · simp [unitLine]
  have he := e 0
  rw [unitLine_zero,add_zero] at he
  simp_rw [e,he]
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero]
  have h := (((((hasDerivAt_id' (0:ℝ)).const_add (g j)).pow 2).neg).div_const (2*1)).exp
  convert (h.const_mul (Real.sqrt (2*Real.pi*1))⁻¹).const_mul C using 1
  ring

variable (m : TiltModel p)

theorem model_w_smooth : ContDiff ℝ ∞ m.w := by
  have hy (k : Face p) : ContDiff ℝ ∞ (fun g => m.y g k) := by
    simp only [TiltModel.y,scoreNoise,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
    apply ContDiff.add contDiff_const
    apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro i _
    fun_prop
  have hm : ContDiff ℝ ∞ (fun g => mass m.ℓ (m.y g)) := by
    unfold mass
    apply ContDiff.add contDiff_const
    apply ContDiff.sum
    intro i _
    exact ((hy i).div_const _).exp
  have hl : ContDiff ℝ ∞ (fun g => logistic m.ℓ (m.y g)) :=
    contDiff_const.div hm (fun g => (mass_pos _ _).ne')
  have hw : ContDiff ℝ ∞ m.W := ((((hy m.i).div_const m.ℓ).exp).mul (hl.pow 2)).div_const m.ℓ
  apply ContDiff.mul _ hw
  unfold standardGaussianDensity gaussianPDFReal
  generalize (Finset.univ : Finset (Fin p)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    apply ContDiff.mul _ ih
    fun_prop (disch := norm_num)

theorem model_w_deriv (j : Fin p) (g : Vector p) : pd j m.w g = m.w g * m.b j g := by
  have hd := (normal_line j g).mul ((model_drift m).law j g)
  rw [unitLine_zero] at hd
  refine (pd_line (model_w_smooth m) g j).unique hd |>.trans ?_
  unfold TiltModel.w
  ring

def TiltModel.reg (u : Vector p → ℝ) (f : TestCore p) (g : Vector p) :=
  moll (m.mass u) f g / m.w g

def TiltModel.err (u : Vector p → ℝ) (f : TestCore p) (j : Fin p) (g : Vector p) :=
  moll (m.current u j) f g - moll (m.mass u) f g * m.b j g

variable {u : Vector p → ℝ}
theorem reg_smooth (hu : MemLp u 2 m.μ) (f : TestCore p) : ContDiff ℝ ∞ (m.reg u f) :=
  (moll_smooth (mass_local m hu) f).div (model_w_smooth m) (fun g => (model_w_pos m g).ne')

theorem reg_flux (hu : MemLp u 2 m.μ) (f : TestCore p) (j : Fin p) (g : Vector p) :
    m.w g * pd j (m.reg u f) g - m.err u f j g =
      pd j (moll (m.mass u) f) g - moll (m.current u j) f g := by
  have h := (pd_line (moll_smooth (mass_local m hu) f) g j).div
    (pd_line (model_w_smooth m) g j) (by rw [unitLine_zero]; exact (model_w_pos m g).ne')
  rw [unitLine_zero,model_w_deriv] at h
  rw [(pd_line (reg_smooth m hu f) g j).unique h]
  unfold TiltModel.err
  have hw := (model_w_pos m g).ne'
  field_simp
  ring

end SharpV9
