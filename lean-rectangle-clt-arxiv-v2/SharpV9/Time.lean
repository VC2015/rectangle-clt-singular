import SharpV9.Link

/-! We isolate what is still missing on the time interval. Both signs
refer to the actual expected test from the manuscript. No comparison
with the target path at either endpoint is assumed. -/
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


def Flow (Q : ℝ → ℝ) (b c E : ℝ) : Prop :=
  ∃ (D i k R : ℝ → ℝ) (α d M : ℝ), 0 ≤ α ∧ α*M ≤ d ∧
    ContinuousOn Q (Icc b c) ∧
    (∀ t ∈ Ioo b c, HasDerivAt Q (D t) t ∧ 0 ≤ i t ∧
      D t ≤ -d*i t + α*k t ∧ k t ≤ M*i t + R t) ∧
    IntegrableOn (fun t => α*R t) (Icc b c) volume ∧
    (∫ t in b..c, α*R t) ≤ E

theorem Flow.bound {Q : ℝ → ℝ} {b c E : ℝ} (h : Flow Q b c E)
    (hbc : b ≤ c) : Q c - Q b ≤ E := by
  obtain ⟨D,i,k,R,α,d,M,hα,hM,hQ,hd,hi,he⟩ := h
  have hh (t) (ht : t ∈ Ioo b c) : D t ≤ α*R t := by
    obtain ⟨_,hn,ha,hb⟩ := hd t ht
    linarith only [ha,mul_le_mul_of_nonneg_left hb hα,mul_le_mul_of_nonneg_right hM hn]
  exact (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hbc hQ
    (fun t ht => (hd t ht).1.hasDerivWithinAt) hi hh).trans he

def Dynamics (B c₀ D : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
    (∀ j, covariance μ (sumVector ξ) j j = 1) →
    ∀ A : Matrix (Fin p) (Fin p) ℝ, A*A.transpose = covariance μ (sumVector ξ) →
    ∀ s : FaceSmoother p, s.faces = Finset.univ →
    B*δ ≤ s.bandwidth → shiftWidth s ≤ c₀ →
    ∀ (g : Fin n → Bool), Balanced μ ξ g →
    ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ 1/2 →
    ∀ (β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ),
      ((β = s.bandwidth ∧ c ≤ (s.bandwidth*(2*(p:ℝ))^3)^2) ∨
        (β = 1 ∧ (1/(2*(p:ℝ))^3)^2 ≤ b)) →
      (∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) →
      ∃ (l : ℝ) (_ : 0 < l) (hpos : |l| ≤ s.bandwidth/9) (hneg : |-l| ≤ s.bandwidth/9),
        let E := D*shiftWidth s*intrinsicBoundaryCoefficient μ ξ A
        Flow (valuePath s μ ξ A hβ hτ hpos) b c E ∧
        Flow (fun t => -valuePath s μ ξ A hβ hτ hneg t) b c E

def cost (D : ℝ) := D + 30*36*36*intrinsicBoundaryConstant

theorem shifted_of_dynamics {B c₀ D : ℝ} (hB : 8 ≤ B) (hc : c₀ ≤ 1)
    (dyn : Dynamics.{u} B c₀ D) : ShiftedComparison.{u} B c₀ (cost D) := by
  intro Ω _ p n μ _ ξ δ h hp hu A hA s hs hd hw b c hb hbc hc' ho
  have hw' : shiftWidth s ≤ c₀ := hw
  have h8 := (mul_le_mul_of_nonneg_right hB h.delta_nonneg).trans hd
  obtain ⟨g,β,τ,hg,hbr,hdens⟩ := interval_density h hp hu A hA s h8 (hw'.trans hc) hb hc' ho
  have ha (t) (ht : t ∈ Icc b c) : Admissible s.bandwidth β τ (noise A t) :=
    (hdens t ht).choose
  have hr := ha b ⟨le_rfl,hbc⟩
  obtain ⟨l,_,hl,hn,hpos,hneg⟩ :=
    dyn μ ξ h hp hu A hA s hs hd hw' g hg b c hb hbc hc' β τ hr.1 hr.2.1 hbr ha
  have hδ : δ ≤ s.bandwidth := by linarith [h.delta_nonneg]
  have ht (t) (ht : t ∈ Icc b c) {u : ℝ} (hu' : |u| ≤ s.bandwidth/9) :
      |valuePath s μ ξ A hr.1 hr.2.1 hu' t + shiftedPath s μ ξ A t| ≤
        15*densityFactor μ ξ A*shiftWidth s :=
    endpoint_actual h hp hg s hs hδ A ⟨hb.trans ht.1,ht.2.trans hc'⟩ (ha t ht) hu'
  have eq : cost D*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p =
      D*shiftWidth s*intrinsicBoundaryCoefficient μ ξ A + 2*(15*densityFactor μ ξ A*shiftWidth s) := by
    unfold cost shiftWidth densityFactor shellFactor
    ring
  rw [eq]
  apply abs_le.mpr
  constructor
  · linarith only [hpos.bound hbc,(abs_le.mp (ht b ⟨le_rfl,hbc⟩ hl)).2,
      (abs_le.mp (ht c ⟨hbc,le_rfl⟩ hl)).1]
  · linarith only [hneg.bound hbc,(abs_le.mp (ht b ⟨le_rfl,hbc⟩ hn)).1,
      (abs_le.mp (ht c ⟨hbc,le_rfl⟩ hn)).2]

def DynamicsTarget : Prop :=
  ∃ B c D : ℝ, 8 ≤ B ∧ 0 < c ∧ c ≤ 1 ∧ 0 ≤ D ∧ Dynamics.{u} B c D

theorem dynamics_to_H1 : DynamicsTarget.{u} → H1Target.{u} := by
  rintro ⟨B,c,D,hB,hc,h1,hD,h⟩
  have hcst : 0 ≤ cost D := by
    have h0 := intrinsicBoundaryConstant_pos
    unfold cost
    positivity
  exact shifted_to_H1 ⟨B,c,cost D,hB,hc,hcst,shifted_of_dynamics hB h1 h⟩

theorem unrestricted_of_dynamics : DynamicsTarget.{u} → UnrestrictedCLT.{u} :=
  fun h => unrestricted_of_H1 (dynamics_to_H1 h)
end SharpV9
