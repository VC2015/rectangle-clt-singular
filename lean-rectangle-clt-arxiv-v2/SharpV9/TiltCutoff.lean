import SharpV9.StationaryFlux

/-! Testing by the cutoff squared times the smoothed quotient bounds its gradient. One square gives constants four and one on the two error terms. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

def energyTest (χ : TestCore p) {U : Vector p → ℝ} (hU : ContDiff ℝ ∞ U) : TestCore p :=
  ⟨fun g => χ.val g * (χ.val g * U g), χ.property.1.mul (χ.property.1.mul hU),
    χ.property.2.mul_right (f':=fun g => χ.val g * U g)⟩

theorem energy_pd (χ : TestCore p) {U : Vector p → ℝ} (hU : ContDiff ℝ ∞ U)
    (j : Fin p) (g : Vector p) :
    pd j (energyTest χ hU).val g = χ.val g * (χ.val g * pd j U g + 2 * U g * pd j χ.val g) := by
  have a := pd_line χ.property.1 g j
  have b := a.mul (a.mul (pd_line hU g j))
  rw [unitLine_zero] at b
  refine ((pd_line (energyTest χ hU).property.1 g j).unique b).trans ?_
  ring

theorem cutoff_scalar {w : ℝ} (hw : 0 < w) (q d v a r : ℝ) :
    w * (q * a)^2 ≤ 2 * (q * (q*a + 2*v*d) * (w*a-r)) +
      (4 * (w * (v*d)^2) + (q*r)^2 / w) := by
  apply sub_nonneg.mp
  rw [show 2 * (q * (q*a + 2*v*d) * (w*a-r)) + (4 * (w * (v*d)^2) + (q*r)^2 / w) -
      w * (q*a)^2 = (w*(q*a+2*v*d)-q*r)^2/w by field_simp; ring]
  exact div_nonneg (sq_nonneg _) hw.le

variable (m : TiltModel p) {u : Vector p → ℝ}

def TiltModel.gradEnergy (χ : TestCore p) (U : Vector p → ℝ) (g : Vector p) :=
  ∑ j, m.w g * (χ.val g * pd j U g)^2
def TiltModel.edgeEnergy (χ : TestCore p) (U : Vector p → ℝ) (g : Vector p) :=
  ∑ j, m.w g * (U g * pd j χ.val g)^2
def TiltModel.errEnergy (χ : TestCore p) (R : Fin p → Vector p → ℝ) (g : Vector p) :=
  ∑ j, (χ.val g * R j g)^2 / m.w g

theorem compact_square {F : Vector p → ℝ} (h : CompactFn F) : CompactFn (fun g => (F g)^2) := by
  simp only [sq]
  exact compact_mul h h.cont

theorem grad_integrable (χ : TestCore p) {U : Vector p → ℝ} (hU : ContDiff ℝ ∞ U) :
    Integrable (m.gradEnergy χ U) volume :=
  compact_vol (compact_sum _ fun j => mul_compact (model_w_cont m)
    (compact_square (compact_mul ⟨χ.property.1.continuous,χ.property.2⟩ (pd_smooth hU j).continuous)))

theorem edge_integrable (χ : TestCore p) {U : Vector p → ℝ} (hU : Continuous U) :
    Integrable (m.edgeEnergy χ U) volume :=
  compact_vol (compact_sum _ fun j => mul_compact (model_w_cont m)
    (compact_square (mul_compact hU (compact_pd χ j))))

theorem err_integrable (χ : TestCore p) {R : Fin p → Vector p → ℝ} (hR : ∀ j, Continuous (R j)) :
    Integrable (m.errEnergy χ R) volume := by
  unfold TiltModel.errEnergy
  simp only [div_eq_mul_inv]
  exact compact_vol (compact_sum _ fun j => compact_mul
    (compact_square (compact_mul ⟨χ.property.1.continuous,χ.property.2⟩ (hR j)))
    ((model_w_cont m).inv₀ fun g => (model_w_pos m g).ne'))

theorem err_cont (hu : MemLp u 2 m.μ) (f : TestCore p) (j : Fin p) :
    Continuous (m.err u f j) :=
  (moll_smooth (current_local m hu j) f).continuous.sub
    ((moll_smooth (mass_local m hu) f).continuous.mul ((model_drift m).drift j))

theorem cutoff_energy (hu : MemLp u 2 m.μ) (h : Stationary m u) (f χ : TestCore p) :
    (∫ g, m.gradEnergy χ (m.reg u f) g) ≤ 4 * (∫ g, m.edgeEnergy χ (m.reg u f) g) +
      ∫ g, m.errEnergy χ (m.err u f) g := by
  let U := m.reg u f
  have hU := reg_smooth m hu f
  let X := energyTest χ hU
  let F := fun g => ∑ j, pd j X.val g * (m.w g * pd j U g - m.err u f j g)
  have hf : Integrable F volume := by
    apply compact_vol
    apply compact_sum
    intro j
    exact compact_mul (compact_pd X j) (((model_w_cont m).mul (pd_smooth hU j).continuous).sub
      (err_cont m hu f j))
  have hf0 : (∫ g, F g) = 0 := stationary_flux m hu h f X
  have he := edge_integrable m χ hU.continuous
  have hr := err_integrable m χ (err_cont m hu f)
  have hh : (∫ g, m.gradEnergy χ U g) ≤ ∫ g, 2 * F g +
      (4 * m.edgeEnergy χ U g + m.errEnergy χ (m.err u f) g) := by
    apply integral_mono (grad_integrable m χ hU) ((hf.const_mul 2).add ((he.const_mul 4).add hr))
    intro g
    unfold TiltModel.gradEnergy TiltModel.edgeEnergy TiltModel.errEnergy F X
    simp only [Pi.add_apply]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [energy_pd]
    exact cutoff_scalar (model_w_pos m g) _ _ _ _ _
  have ih : Integrable (fun g => 4 * m.edgeEnergy χ U g + m.errEnergy χ (m.err u f) g) volume := (he.const_mul 4).add hr
  rw [integral_add (hf.const_mul 2) ih,integral_const_mul,
    hf0,mul_zero,zero_add,integral_add (he.const_mul 4) hr,integral_const_mul] at hh
  exact hh

end SharpV9
