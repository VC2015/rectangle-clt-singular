import SharpV9.TiltLebesgue

/-! Reflect a compact smooth kernel at each point and test the stationary equation. Differentiation of the convolutions gives a classical equation with smooth coefficients. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped Convolution

def moll (a : Vector p → ℝ) (f : TestCore p) :=
  a ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f.val

theorem moll_smooth {a : Vector p → ℝ} (ha : LocallyIntegrable a volume) (f : TestCore p) :
    ContDiff ℝ ∞ (moll a f) :=
  f.property.2.contDiff_convolution_right _ ha f.property.1

theorem moll_int {a : Vector p → ℝ} (ha : LocallyIntegrable a volume) (f : TestCore p) (z : Vector p) :
    Integrable (fun g => a g * f.val (z-g)) volume :=
  f.property.2.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ha f.property.1.continuous z

theorem moll_pd {a : Vector p → ℝ} (ha : LocallyIntegrable a volume) (f : TestCore p)
    (j : Fin p) : pd j (moll a f) = moll a (corePartial f j) := by
  funext z
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hd := f.property.2.hasFDerivAt_convolution_right L ha
    (f.property.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) z
  unfold pd moll
  rw [hd.fderiv,convolution_precompR_apply L ha (f.property.2.fderiv ℝ)
    (f.property.1.continuous_fderiv (by simp))]
  rfl

theorem reflect_second (f : TestCore p) (z g : Vector p) (j : Fin p) :
    pd j (pd j (reflectTest f z).val) g = pd j (pd j f.val) (z-g) := by
  let k := reflectTest (corePartial f j) z
  have eq : pd j (reflectTest f z).val = (-1:ℝ) • k.val := by
    funext y
    rw [reflect_pd, Pi.smul_apply,smul_eq_mul,neg_one_mul]
    rfl
  rw [eq,pd_scale k.property.1,Pi.smul_apply,smul_eq_mul,neg_one_mul]
  unfold k
  rw [reflect_pd,neg_neg]
  rfl

theorem local_mul_cont {a c : Vector p → ℝ} (ha : LocallyIntegrable a volume) (hc : Continuous c) :
    LocallyIntegrable (fun g => a g * c g) volume :=
  locallyIntegrable_iff.mpr fun _ hK => (ha.integrableOn_isCompact hK).mul_continuousOn hc.continuousOn hK

variable (m : TiltModel p) {u : Vector p → ℝ}

def TiltModel.mass (u : Vector p → ℝ) (g : Vector p) := m.w g * u g
def TiltModel.current (u : Vector p → ℝ) (j : Fin p) (g : Vector p) := m.mass u g * m.b j g

theorem mass_local (hu : MemLp u 2 m.μ) : LocallyIntegrable (m.mass u) volume :=
  ((model_integrable_iff m u).mp (hu.integrable (by norm_num))).locallyIntegrable

theorem current_local (hu : MemLp u 2 m.μ) (j : Fin p) : LocallyIntegrable (m.current u j) volume :=
  local_mul_cont (mass_local m hu) ((model_drift m).drift j)

theorem stationary_pde (hu : MemLp u 2 m.μ) (h : Stationary m u) (f : TestCore p)
    (z : Vector p) :
    ∑ j, (pd j (pd j (moll (m.mass u) f)) z - pd j (moll (m.current u j) f) z) = 0 := by
  let H := fun (j : Fin p) (g : Vector p) =>
    m.mass u g * pd j (pd j f.val) (z-g) - m.current u j g * pd j f.val (z-g)
  have i1 (j) := moll_int (mass_local m hu) (corePartial (corePartial f j) j) z
  have i2 (j) := moll_int (current_local m hu j) (corePartial f j) z
  have hi (j) : Integrable (H j) volume := (i1 j).sub (i2 j)
  have he (j) : pd j (pd j (moll (m.mass u) f)) z - pd j (moll (m.current u j) f) z =
      ∫ g, H j g := by
    rw [moll_pd (mass_local m hu),moll_pd (mass_local m hu),moll_pd (current_local m hu j)]
    exact (integral_sub (i1 j) (i2 j)).symm
  simp_rw [he]
  rw [←integral_finset_sum _ (fun j _ => hi j)]
  refine Eq.trans ?_ (h (reflectTest f z))
  congr 1
  funext g
  unfold generator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold genTerm H TiltModel.current TiltModel.mass
  rw [reflect_second,reflect_pd]
  ring

end SharpV9
