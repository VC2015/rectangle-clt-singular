import SharpV9.TiltGenerator

/-! Identify the orthogonal complement of the range with weak solutions of the stationary equation. Constancy of those solutions gives density and hence the variational equality. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped InnerProductSpace
universe u
variable (m : TiltModel p)

def WeakConstancy (m : TiltModel p) : Prop :=
  ∀ u : Vector p → ℝ, MemLp u 2 m.μ →
    (∀ f : TestCore p, (∫ g, generator m.b f g * u g ∂m.μ) = 0) →
      ∃ a : ℝ, ∀ᵐ g ∂m.μ, u g = a

def TiltLiouville : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ m : TiltModel p, (∀ j, (m.A*m.A.transpose) j j = 1) →
    m.t ∈ Ioo (0:ℝ) (1/2) → WeakConstancy m

def TiltModel.one : Lp ℝ 2 m.μ := (memLp_const (μ:=m.μ) (p:=2) (1:ℝ)).toLp _

theorem one_ae : ⇑m.one =ᵐ[m.μ] (fun _ => 1) :=
  (memLp_const (μ:=m.μ) (p:=2) (1:ℝ)).coeFn_toLp

theorem L_center (f : coreSpace p) : ⟪m.L f,m.one⟫_ℝ = 0 := by
  rw [L_inner,←generator_mean m f]
  apply integral_congr_ae
  filter_upwards [one_ae m] with g hg
  rw [hg,mul_one]

theorem tilted_closure (h : WeakConstancy m) :
    closure (Set.range m.L) = {u | ⟪u,m.one⟫_ℝ = 0} := by
  apply generator_closure m.L m.one (L_center m)
  intro u hu
  have he (f : TestCore p) : (∫ g, generator m.b f g * u g ∂m.μ) = 0 :=
    (L_inner m f u).symm.trans (hu f)
  obtain ⟨a,ha⟩ := h u (Lp.memLp u) he
  refine ⟨a,Lp.ext ?_⟩
  filter_upwards [ha,one_ae m,Lp.coeFn_smul a m.one] with g hg ho hs
  simp only [hg,hs,Pi.smul_apply,ho,smul_eq_mul,mul_one]

def TiltModel.score (v : Faces p) : Lp ℝ 2 m.μ := (score_mem m v).toLp _

theorem score_ae (v : Faces p) : ⇑(m.score v) =ᵐ[m.μ] m.centered v :=
  (score_mem m v).coeFn_toLp

theorem inner_scalar (x y : ℝ) : ⟪x,y⟫_ℝ = y*x := rfl

theorem score_center (v : Faces p) : ⟪m.score v,m.one⟫_ℝ = 0 := by
  rw [L2.inner_def,←score_mean m v]
  apply integral_congr_ae
  filter_upwards [score_ae m v,one_ae m] with g hg ho
  simp only [hg,ho,inner_scalar,one_mul,mul_one]

theorem error_norm (f : coreSpace p) (v : Faces p) :
    ‖m.L f + m.score v‖^2 = ∫ g, m.square v f g ∂standardGaussian p := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have eq := model_integral m (fun g => (generator m.b f g + m.centered v g)^2)
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards [L_ae m f,score_ae m v,Lp.coeFn_add (m.L f) (m.score v)] with g hf hv hh
  simp only [hh,Pi.add_apply,hf,hv,inner_scalar,sq]

theorem score_approx_of_liouville (h : TiltLiouville) : ScoreApprox := by
  intro p hp m hu ht v ε hε
  have hc : -m.score v ∈ closure (Set.range m.L) := by
    rw [tilted_closure m (h hp m hu ht)]
    change ⟪-m.score v,m.one⟫_ℝ = 0
    rw [inner_neg_left,score_center,neg_zero]
  by_contra! hn
  have hs : IsClosed {w : Lp ℝ 2 m.μ | ε ≤ ‖w + m.score v‖^2} :=
    isClosed_le continuous_const ((continuous_id.add continuous_const).norm.pow 2)
  have hsub : Set.range m.L ⊆ {w | ε ≤ ‖w + m.score v‖^2} := by
    rintro _ ⟨f,rfl⟩
    change ε ≤ ‖m.L f + m.score v‖^2
    rw [error_norm]
    exact hn f
  have hz : ε ≤ ‖-m.score v + m.score v‖^2 := closure_minimal hsub hs hc
  simp only [neg_add_cancel,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hz
  exact (not_le_of_gt hε) hz

theorem H1_of_tilt_liouville (h : TiltLiouville) : H1Target.{u} :=
  H1_of_score_approx (score_approx_of_liouville h)

theorem unrestricted_of_tilt_liouville (h : TiltLiouville) : UnrestrictedCLT.{u} :=
  unrestricted_of_H1 (H1_of_tilt_liouville h)

end SharpV9
