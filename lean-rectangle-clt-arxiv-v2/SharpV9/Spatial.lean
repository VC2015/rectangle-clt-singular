import SharpV9.SmoothEdge

/-! Both integrated errors are now controlled on the actual law. The only
remaining estimates in this route to H.1 are spatial and deterministic. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

theorem integrated_drift (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (hs : shiftWidth s ≤ 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l b c : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) :
    (∫ t in b..c, |meanDrift μ ξ s t (driftField s A hβ hτ hd t)|) ≤
      driftConstant ridgeConstant*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A :=
  integrated_drift_of_ridge ridgeConstant_pos.le smooth_ridge_estimate h hp hu hg s hδ hs
    A hA hβ hτ hd hb hbc hc ha

def SpatialTarget : Prop :=
  ∃ B d : ℝ, 8 ≤ B ∧ 0 < d ∧ d ≤ 1/9 ∧
    ∀ {p : ℕ}, 1 ≤ p → ∀ (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ),
    (∀ j, (A*A.transpose) j j = 1) →
    ∀ {β τ l t δ : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9),
    0 < δ → B*δ ≤ s.bandwidth → |l| = d*s.bandwidth → t ∈ Ioo (0:ℝ) (1/2) →
    LocalBounds s A hb ht hd t δ (|l|/64)

theorem local_drift_of_spatial : SpatialTarget → LocalDriftTarget.{u} := by
  rintro ⟨B,d,hB,hd,h9,hh⟩
  have hD : 0 ≤ driftConstant ridgeConstant := by
    have h₁ := intrinsicBoundaryConstant_pos
    have h₂ := ridgeConstant_pos
    unfold driftConstant
    positivity
  refine ⟨B,1,d,driftConstant ridgeConstant,hB,zero_lt_one,le_rfl,hd,h9,hD,?_⟩
  intro Ω _ p n μ _ ξ δ h hp hu A hA s _ he hw g hg b c hb hbc hc β τ hβ hτ _ ha l hl hld
  have hδ : δ ≤ s.bandwidth :=
    (le_mul_of_one_le_left h.delta_nonneg (by linarith : 1 ≤ B)).trans he
  refine ⟨?_,integrated_drift h hp hu hg s hδ hw A hA hβ hτ hl hb hbc hc ha⟩
  intro t ht
  exact hh hp s A (by rw [hA]; exact hu) hβ hτ hl (h.delta_pos hp hu) he hld
    ⟨hb.trans_lt ht.1,ht.2.trans_le hc⟩

theorem H1_of_spatial : SpatialTarget → H1Target.{u} :=
  fun hs => local_drift_to_H1 (local_drift_of_spatial hs)

theorem unrestricted_of_spatial : SpatialTarget → UnrestrictedCLT.{u} :=
  fun hs => unrestricted_of_H1 (H1_of_spatial hs)

end SharpV9
