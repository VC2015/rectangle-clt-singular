import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.NormedSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Appendix H, Step 3. The analytic integration by parts and Liouville
claims are inputs. Closure, completion of squares and the infimum argument
are proved here. There is no assumption that the infimum is attained. -/
noncomputable section
namespace SharpV9
open Set Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- If the only vectors orthogonal to the generator range are constant,
its closure is exactly the orthogonal complement of the constants. -/
theorem generator_closure [CompleteSpace E] (L : F →ₗ[ℝ] E) (one : E)
    (center : ∀ f, ⟪L f, one⟫_ℝ = 0)
    (liouville : ∀ u, (∀ f, ⟪L f,u⟫_ℝ = 0) → ∃ a : ℝ, u = a • one) :
    closure (Set.range L) = {x | ⟪x,one⟫_ℝ = 0} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    rintro _ ⟨f,rfl⟩
    exact center f
  · intro x hx
    change ⟪x,one⟫_ℝ = 0 at hx
    change x ∈ (LinearMap.range L).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro u hu
    obtain ⟨a,rfl⟩ := liouville u (fun f => hu _ ⟨f,rfl⟩)
    rw [real_inner_comm,inner_smul_right,hx,mul_zero]

omit [InnerProductSpace ℝ E] in
/-- This is the transfer from the C² core in Cordero-Erausquin,
Fradelizi and Maurey to a smooth core given convergence of the generators. -/
theorem smooth_core {A B : Type*} {L : A → E} {M : B → E} {H : Set E}
    (h : closure (Set.range L) = H)
    (sub : Set.range M ⊆ Set.range L)
    (approx : ∀ a, ∃ f : ℕ → B, Tendsto (fun i => M (f i)) atTop (𝓝 (L a))) :
    closure (Set.range M) = H := by
  rw [← h]
  refine Set.Subset.antisymm (closure_mono sub) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨a,rfl⟩
  obtain ⟨f,hf⟩ := approx a
  exact mem_closure_of_tendsto hf (Eventually.of_forall fun i => ⟨f i,rfl⟩)

/-- The two identities for the mixed term and the Bochner energy imply
the variational formula for the negative log-Hessian on a fixed vector. -/
theorem curvature_glb {A : Type*} (L : A → E) (ψ : E)
    (d : ℝ) (mixed bochner cost : A → ℝ)
    (hdense : ψ ∈ closure (Set.range L))
    (hibp : ∀ f, mixed f = -⟪L f,ψ⟫_ℝ)
    (hboch : ∀ f, bochner f = ‖L f‖^2)
    (hcost : ∀ f, cost f = d + 2*mixed f + bochner f) :
    IsGLB (Set.range cost) (d - ‖ψ‖^2) := by
  have hid (f : A) : cost f = d - ‖ψ‖^2 + ‖L f-ψ‖^2 := by
    rw [hcost,hibp,hboch,norm_sub_sq_real]
    ring
  constructor
  · rintro _ ⟨f,rfl⟩
    rw [hid]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro z hz
    have hcl : IsClosed {v : E | z ≤ d - ‖ψ‖^2 + ‖v-ψ‖^2} :=
      isClosed_le continuous_const (continuous_const.add
        ((continuous_id.sub continuous_const).norm.pow 2))
    have hsub : Set.range L ⊆ {v : E | z ≤ d - ‖ψ‖^2 + ‖v-ψ‖^2} := by
      rintro _ ⟨f,rfl⟩
      exact (hz (Set.mem_range_self f)).trans_eq (hid f)
    have h := closure_minimal hsub hcl hdense
    change z ≤ d - ‖ψ‖^2 + ‖ψ-ψ‖^2 at h
    simpa using h

theorem curvature_nonneg {A : Type*} {cost : A → ℝ} {C : ℝ}
    (h : IsGLB (Set.range cost) C) (hn : ∀ a, 0 ≤ cost a) : 0 ≤ C := by
  apply h.2
  rintro _ ⟨a,rfl⟩
  exact hn a

theorem curvature_transfer {A : Type*} {p q : A → ℝ} {C D K : ℝ}
    (hp : IsGLB (Set.range p) C) (hq : IsGLB (Set.range q) D)
    (hk : 0 < K) (hle : ∀ f, q f ≤ K*p f) : D ≤ K*C := by
  rw [mul_comm, ← div_le_iff₀ hk]
  apply hp.2
  rintro _ ⟨f,rfl⟩
  exact (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact (hq.1 (Set.mem_range_self f)).trans (hle f))
end SharpV9
