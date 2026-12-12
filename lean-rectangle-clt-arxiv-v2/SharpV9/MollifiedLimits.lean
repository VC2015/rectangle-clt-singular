import SharpV9.CompactLimit

/-! The same integrable majorant w times u squared controls the mass and each drift current on compact sets. Its smoothed versions preserve the integral. This proves the three limits without any regularity assumption on the weak solution. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open Filter
open scoped Topology
variable (m : TiltModel p) {u : Vector p → ℝ}

def TiltModel.major (u : Vector p → ℝ) (g : Vector p) := m.w g * (u g)^2

theorem major_int (hu : MemLp u 2 m.μ) : Integrable (m.major u) volume :=
  (model_integrable_iff m _).mp ((memLp_two_iff_integrable_sq hu.1).mp hu)

theorem major_nonneg (u : Vector p → ℝ) (g : Vector p) : 0 ≤ m.major u g :=
  mul_nonneg (model_w_pos m g).le (sq_nonneg _)

theorem mass_control (hu : MemLp u 2 m.μ) : LocalControl (avg (m.major u)) (avg (m.mass u)) := by
  apply avg_control (mass_local m hu) (major_int m hu) (model_w_cont m) _ (major_nonneg m u)
  intro g
  unfold TiltModel.mass TiltModel.major
  ring

theorem reg_control (hu : MemLp u 2 m.μ) :
    LocalControl (avg (m.major u)) (fun n => m.reg u (kernelTest p n)) := by
  have h := control_mul (mass_control m hu)
    ((model_w_cont m).inv₀ fun g => (model_w_pos m g).ne')
  simpa only [TiltModel.reg,div_eq_mul_inv,avg] using h

theorem err_control (hu : MemLp u 2 m.μ) (j : Fin p) :
    LocalControl (avg (m.major u)) (fun n => m.err u (kernelTest p n) j) := by
  have hb := (model_drift m).drift j
  refine control_sub (avg_control (current_local m hu j) (major_int m hu)
    ((model_w_cont m).mul (hb.pow 2)) ?_ (major_nonneg m u)) (control_mul (mass_control m hu) hb)
  intro g
  unfold TiltModel.current TiltModel.mass TiltModel.major
  ring

theorem reg_ae (hu : MemLp u 2 m.μ) :
    ∀ᵐ g ∂volume, Tendsto (fun n => m.reg u (kernelTest p n) g) atTop (𝓝 (u g)) := by
  filter_upwards [avg_ae (mass_local m hu)] with g hg
  have h := hg.div_const (m.w g)
  rw [TiltModel.mass,mul_div_cancel_left₀ _ (model_w_pos m g).ne'] at h
  exact h

theorem err_ae (hu : MemLp u 2 m.μ) (j : Fin p) :
    ∀ᵐ g ∂volume, Tendsto (fun n => m.err u (kernelTest p n) j g) atTop (𝓝 0) := by
  filter_upwards [avg_ae (mass_local m hu),avg_ae (current_local m hu j)] with g hg hj
  have h := hj.sub (hg.mul_const (m.b j g))
  rw [TiltModel.current,sub_self] at h
  exact h

theorem edge_limit (hu : MemLp u 2 m.μ) (χ : TestCore p) :
    Tendsto (fun n => ∫ g, m.edgeEnergy χ (m.reg u (kernelTest p n)) g) atTop
      (𝓝 (∫ g, m.edgeEnergy χ u g)) := by
  let c := fun g => ∑ j, m.w g * (pd j χ.val g)^2
  have hc : CompactFn c := compact_sum _ fun j =>
    mul_compact (model_w_cont m) (compact_square (compact_pd χ j))
  have he (U : Vector p → ℝ) : m.edgeEnergy χ U = fun g => c g * (U g)^2 := by
    funext g
    unfold TiltModel.edgeEnergy c
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  exact square_limit (major_int m hu) (major_nonneg m u) hc (reg_control m hu)
    (fun n => (reg_smooth m hu _).continuous) (reg_ae m hu)

theorem commutator_limit (hu : MemLp u 2 m.μ) (χ : TestCore p) :
    Tendsto (fun n => ∫ g, m.errEnergy χ (m.err u (kernelTest p n)) g) atTop (𝓝 0) := by
  let c := fun g => (χ.val g)^2 * (m.w g)⁻¹
  have hc : CompactFn c := compact_mul
    (compact_square (show CompactFn χ.val from ⟨χ.property.1.continuous,χ.property.2⟩))
    ((model_w_cont m).inv₀ fun g => (model_w_pos m g).ne')
  let E := fun n j g => c g * (m.err u (kernelTest p n) j g)^2
  have he (n) : (∫ g, m.errEnergy χ (m.err u (kernelTest p n)) g) =
      ∑ j, ∫ g, E n j g := by
    rw [←integral_finset_sum _ (fun j _ => compact_vol (compact_mul hc
      ((err_cont m hu (kernelTest p n) j).pow 2)))]
    congr 1
    funext g
    unfold TiltModel.errEnergy c
    exact Finset.sum_congr rfl fun j _ => by ring
  have ht (j : Fin p) : Tendsto (fun n => ∫ g, E n j g) atTop (𝓝 0) := by
    have hx := square_limit (f:=fun _ => 0) (major_int m hu) (major_nonneg m u) hc
      (err_control m hu j) (fun n => err_cont m hu _ j) (err_ae m hu j)
    simpa only [E,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,integral_zero] using hx
  simp_rw [he]
  simpa using tendsto_finset_sum Finset.univ (fun j _ => ht j)

theorem smooth_limit (hu : MemLp u 2 m.μ) : SmoothLimit m u := by
  refine ⟨kernelTest p,commutator_limit m hu,edge_limit m hu,fun j f => ?_⟩
  exact linear_limit (major_int m hu) (major_nonneg m u) (compact_pd f j) (reg_control m hu)
    (fun n => (reg_smooth m hu _).continuous) (reg_ae m hu)

end SharpV9
