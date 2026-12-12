import SharpV9.SmoothDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The smoothed stationary equation can now be tested against a compact smooth function. The resulting flux contains precisely the drift commutator. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

theorem compact_vol {F : Vector p → ℝ} (hf : CompactFn F) : Integrable F volume :=
  hf.cont.integrable_of_hasCompactSupport hf.supp

theorem volume_ibp (f : TestCore p) {X : Vector p → ℝ} (hX : ContDiff ℝ ∞ X) (j : Fin p) :
    (∫ g, f.val g * pd j X g) = -∫ g, pd j f.val g * X g := by
  have hf : CompactFn f.val := ⟨f.property.1.continuous,f.property.2⟩
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v:=Pi.single j 1) (compact_vol (compact_mul (compact_pd f j) hX.continuous))
    (compact_vol (compact_mul hf (pd_smooth hX j).continuous))
    (compact_vol (compact_mul hf hX.continuous))
    (f.property.1.differentiable (by simp)) (hX.differentiable (by simp))

variable (m : TiltModel p) {u : Vector p → ℝ}

def TiltModel.flux (u : Vector p → ℝ) (f : TestCore p) (j : Fin p) :=
  pd j (moll (m.mass u) f) - moll (m.current u j) f

theorem flux_smooth (hu : MemLp u 2 m.μ) (f : TestCore p) (j : Fin p) :
    ContDiff ℝ ∞ (m.flux u f j) :=
  (pd_smooth (moll_smooth (mass_local m hu) f) j).sub (moll_smooth (current_local m hu j) f)

theorem flux_div (hu : MemLp u 2 m.μ) (h : Stationary m u) (f : TestCore p)
    (g : Vector p) : ∑ j, pd j (m.flux u f j) g = 0 := by
  refine Eq.trans ?_ (stationary_pde m hu h f g)
  apply Finset.sum_congr rfl
  intro j _
  exact (pd_line (flux_smooth m hu f j) g j).unique
    ((pd_line (pd_smooth (moll_smooth (mass_local m hu) f) j) g j).sub
    (pd_line (moll_smooth (current_local m hu j) f) g j))

theorem stationary_flux (hu : MemLp u 2 m.μ) (h : Stationary m u) (f χ : TestCore p) :
    (∫ g, ∑ j, pd j χ.val g * (m.w g * pd j (m.reg u f) g - m.err u f j g)) = 0 := by
  have he (j g) : m.w g * pd j (m.reg u f) g - m.err u f j g = m.flux u f j g :=
    reg_flux m hu f j g
  have hc : CompactFn χ.val := ⟨χ.property.1.continuous,χ.property.2⟩
  have hi (j) := compact_vol (compact_mul (compact_pd χ j) (flux_smooth m hu f j).continuous)
  have hj (j) := compact_vol (compact_mul hc (pd_smooth (flux_smooth m hu f j) j).continuous)
  simp_rw [he]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  have heq (j) : (∫ g, pd j χ.val g * m.flux u f j g) =
      -∫ g, χ.val g * pd j (m.flux u f j) g := by
    rw [volume_ibp χ (flux_smooth m hu f j),neg_neg]
  simp_rw [heq]
  rw [Finset.sum_neg_distrib,←integral_finset_sum _ (fun j _ => hj j)]
  simp only [←Finset.mul_sum,flux_div m hu h f,mul_zero,integral_zero,neg_zero]

end SharpV9
