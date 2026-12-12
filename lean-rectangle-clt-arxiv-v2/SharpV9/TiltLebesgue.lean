import SharpV9.WeakGradient

/-! The law of the tilt has a strictly positive continuous density. This transfers local integrability to Lebesgue measure and brings the weak equation into the form needed for smoothing. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

variable (m : TiltModel p)

def TiltModel.w (g : Vector p) := standardGaussianDensity p g * m.W g

theorem model_w_pos (g : Vector p) : 0 < m.w g :=
  mul_pos (standardGaussianDensity_pos p g) (weight_bounds m.hl (m.y g) m.i).1

theorem model_w_cont : Continuous m.w := by
  apply Continuous.mul _ (model_drift m).cont
  unfold standardGaussianDensity gaussianPDFReal
  apply continuous_finset_prod
  intro j _
  fun_prop

theorem model_ac : m.μ ≪ volume := by
  unfold TiltModel.μ
  rw [standardGaussian_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

theorem model_volume (F : Vector p → ℝ) :
    (∫ g, F g ∂m.μ) = ∫ g, m.w g * F g := by
  rw [model_integral,standardGaussian_integral_density_mul]
  simp only [TiltModel.w,mul_assoc]

theorem model_integrable_iff (F : Vector p → ℝ) :
    Integrable F m.μ ↔ Integrable (fun g => m.w g * F g) volume := by
  unfold TiltModel.μ
  rw [integrable_withDensity_iff_integrable_smul' (model_drift m).cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),standardGaussian_integrable_density_mul_iff]
  have h (g) : 0 ≤ m.W g := (weight_bounds m.hl (m.y g) m.i).1.le
  simp only [ENNReal.toReal_ofReal (h _),smul_eq_mul,TiltModel.w,mul_assoc]

theorem model_local {F : Vector p → ℝ} (hf : Integrable F m.μ) :
    LocallyIntegrable F volume := by
  have hi := (model_integrable_iff m F).mp hf
  have hc : Continuous (fun g => (m.w g)⁻¹) :=
    (model_w_cont m).inv₀ (fun g => (model_w_pos m g).ne')
  rw [locallyIntegrable_iff]
  intro K hK
  have ht := hi.integrableOn.mul_continuousOn hc.continuousOn hK
  have he : (fun g => m.w g * F g * (m.w g)⁻¹) = F := by
    funext g
    rw [mul_comm (m.w g),mul_assoc,mul_inv_cancel₀ (model_w_pos m g).ne',mul_one]
  rwa [he] at ht

def Stationary (m : TiltModel p) (u : Vector p → ℝ) : Prop :=
  ∀ f : TestCore p, (∫ g, (m.w g * u g) * generator m.b f g) = 0

theorem stationary_iff (u : Vector p → ℝ) :
    Stationary m u ↔ ∀ f : TestCore p, (∫ g, generator m.b f g * u g ∂m.μ) = 0 := by
  have e (f : TestCore p) : (∫ g, generator m.b f g * u g ∂m.μ) =
      ∫ g, (m.w g * u g) * generator m.b f g := by
    rw [model_volume]
    congr 1
    funext g
    ring
  simp only [Stationary,e]

def WeakFlatTarget : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ m : TiltModel p, (∀ j, (m.A*m.A.transpose) j j = 1) →
    m.t ∈ Ioo (0:ℝ) (1/2) → ∀ u, MemLp u 2 m.μ → Stationary m u → WeakFlat u

theorem liouville_of_weak_flat (h : WeakFlatTarget) : TiltLiouville := by
  intro p hp m hu ht u hi he
  have hf := h hp m hu ht u hi ((stationary_iff m u).mpr he)
  obtain ⟨a,ha⟩ := flat_constant (model_local m (hi.integrable (by norm_num))) hf
  exact ⟨a,(model_ac m).ae_le ha⟩

universe u
theorem H1_of_weak_flat (h : WeakFlatTarget) : H1Target.{u} :=
  H1_of_tilt_liouville (liouville_of_weak_flat h)

theorem unrestricted_of_weak_flat (h : WeakFlatTarget) : UnrestrictedCLT.{u} :=
  unrestricted_of_H1 (H1_of_weak_flat h)

end SharpV9
