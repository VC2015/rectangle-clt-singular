import SharpV9.Regularity

/-! The remaining estimates are local bounds on derivatives and
integrals of two explicit functions of the masked law. The argument
from these estimates to the theorem requires no further comparison
hypothesis about expectations of the perturbed tests. -/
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

open Matrix

theorem signed_flow (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l σ d b c D : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hσ : |σ| ≤ 1) (hsg : σ*l = |l|) (hl : |l| = d*s.bandwidth)
    (hb0 : 0 ≤ b) (hc : c ≤ 1/2)
    (hs : ∀ t ∈ Ioo b c, LocalBounds s A hb ht hd t δ (|l|/64))
    (he : (∫ t in b..c, residual μ ξ s A hb ht hd t) ≤
      D*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A) :
    Flow (fun t => σ * valuePath s μ ξ A hb ht hd t) b c
      ((d*D/16)*shiftWidth s*intrinsicBoundaryCoefficient μ ξ A) := by
  refine flow_actual h s A hA hb ht hd hσ hsg hb0 hc (by positivity) (by linarith) hs ?_ ?_
  · have hcont := residual_continuous h s A hb ht hd
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_const.mul
    exact hcont.mono fun t htm => ⟨hb0.trans htm.1,htm.2.trans (by linarith)⟩
  · rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*(|l|/64))).trans
    rw [hl,shiftWidth]
    exact le_of_eq (by ring)

def LocalAndIntegral (B c₀ d D : ℝ) : Prop :=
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
      ∀ (l : ℝ) (hd : |l| ≤ s.bandwidth/9), |l| = d*s.bandwidth →
      (∀ t ∈ Ioo b c, LocalBounds s A hβ hτ hd t δ (|l|/64)) ∧
      (∫ t in b..c, residual μ ξ s A hβ hτ hd t) ≤
        D*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A

theorem dynamics_of_estimates {B c₀ d D : ℝ} (hd : 0 < d) (hd' : d ≤ 1/9)
    (ha : LocalAndIntegral.{u} B c₀ d D) : Dynamics.{u} B c₀ (d*D/16) := by
  intro Ω _ p n μ _ ξ δ h hp hu A hA s hs he hw g hg b c hb hbc hc β τ hβ hτ hr ht
  let l := d*s.bandwidth
  have hl : 0 < l := mul_pos hd s.bandwidth_pos
  have hp' : |l| ≤ s.bandwidth/9 := by
    rw [abs_of_pos hl]
    exact (mul_le_mul_of_nonneg_right hd' s.bandwidth_pos.le).trans (le_of_eq (by ring))
  have hn : |-l| ≤ s.bandwidth/9 := by rw [abs_neg]; exact hp'
  have hh := ha μ ξ h hp hu A hA s hs he hw g hg b c hb hbc hc β τ hβ hτ hr ht
  have ep : |l| = d*s.bandwidth := abs_of_pos hl
  have en : |-l| = d*s.bandwidth := by rw [abs_neg,ep]
  obtain ⟨hsp,hep⟩ := hh l hp' ep
  obtain ⟨hsn,hen⟩ := hh (-l) hn en
  refine ⟨l,hl,hp',hn,?_,?_⟩
  · simpa only [one_mul] using signed_flow h s A hA hβ hτ hp' (σ:=1) (by norm_num)
      (by rw [one_mul,abs_of_pos hl]) ep hb hc hsp hep
  · simpa only [neg_one_mul] using signed_flow h s A hA hβ hτ hn (σ:= -1) (by norm_num)
      (by rw [neg_one_mul,neg_neg,abs_neg,abs_of_pos hl]) en hb hc hsn hen

def EstimatesTarget : Prop :=
  ∃ B c d D : ℝ, 8 ≤ B ∧ 0 < c ∧ c ≤ 1 ∧ 0 < d ∧ d ≤ 1/9 ∧ 0 ≤ D ∧
    LocalAndIntegral.{u} B c d D

theorem estimates_to_H1 : EstimatesTarget.{u} → H1Target.{u} := by
  rintro ⟨B,c,d,D,hB,hc,h1,hd,h9,hD,h⟩
  exact dynamics_to_H1 ⟨B,c,d*D/16,hB,hc,h1,by positivity,dynamics_of_estimates hd h9 h⟩

theorem unrestricted_of_estimates : EstimatesTarget.{u} → UnrestrictedCLT.{u} :=
  fun h => unrestricted_of_H1 (estimates_to_H1 h)
end SharpV9
