import SharpV9.TiltSpace

/-! Realize the actual generator as a linear map on the smooth core, with values in the Hilbert space of the face tilt. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped InnerProductSpace

def coreSpace (p : ℕ) : Submodule ℝ (Vector p → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by simp [HasCompactSupport,tsupport,Function.support]⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := fun c {f} hf => by
    refine ⟨hf.1.const_smul c, ?_⟩
    change HasCompactSupport (fun x => c • f x)
    exact HasCompactSupport.smul_left (f:=fun _ => c) hf.2

theorem pd_plus {f h : Vector p → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (j : Fin p) :
    pd j (f+h) = pd j f + pd j h := by
  funext g
  exact (pd_line (hf.add hh) g j).unique ((pd_line hf g j).add (pd_line hh g j))

theorem pd_scale {f : Vector p → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (j : Fin p) :
    pd j (c • f) = c • pd j f := by
  funext g
  exact (pd_line (hf.const_smul c) g j).unique ((pd_line hf g j).const_mul c)

variable (m : TiltModel p)

theorem gen_plus (f h : coreSpace p) :
    generator m.b (f+h : coreSpace p) = generator m.b f + generator m.b h := by
  funext g
  simp only [generator,genTerm,Submodule.coe_add,Pi.add_apply]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hf : ContDiff ℝ ∞ f.val := f.property.1
  have hh : ContDiff ℝ ∞ h.val := h.property.1
  rw [pd_plus hf hh,pd_plus (pd_smooth hf j) (pd_smooth hh j)]
  simp only [Pi.add_apply]
  ring

theorem gen_scale (c : ℝ) (f : coreSpace p) :
    generator m.b (c • f : coreSpace p) = c • generator m.b f := by
  funext g
  simp only [generator,genTerm,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : ContDiff ℝ ∞ f.val := f.property.1
  rw [pd_scale hf,pd_scale (pd_smooth hf j)]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

def TiltModel.L : coreSpace p →ₗ[ℝ] Lp ℝ 2 m.μ where
  toFun f := (generator_mem m f).toLp _
  map_add' f h := by
    apply Lp.ext
    refine (generator_mem m (f+h : coreSpace p)).coeFn_toLp.trans ?_
    rw [gen_plus]
    exact (Filter.EventuallyEq.add (generator_mem m f).coeFn_toLp.symm
      (generator_mem m h).coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm
  map_smul' c f := by
    apply Lp.ext
    refine (generator_mem m (c • f : coreSpace p)).coeFn_toLp.trans ?_
    rw [gen_scale]
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c ((generator_mem m f).toLp _)).symm
    filter_upwards [(generator_mem m f).coeFn_toLp] with g hg
    simp only [Pi.smul_apply,hg]

theorem L_ae (f : coreSpace p) : ⇑(m.L f) =ᵐ[m.μ] generator m.b f :=
  (generator_mem m f).coeFn_toLp

theorem L_inner (f : coreSpace p) (u : Lp ℝ 2 m.μ) :
    ⟪m.L f,u⟫_ℝ = ∫ g, generator m.b f g * u g ∂m.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L_ae m f] with g hg
  rw [hg]
  exact mul_comm (u g) _

end SharpV9
