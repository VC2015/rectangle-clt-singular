import SharpV9.RegBound

/-! After the regularization estimate, the only remaining time integral
is the drift. We keep the absolute value outside the expectation. -/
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


theorem residual_of_drift (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    {β τ l : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hr : (β = s.bandwidth ∧ c ≤ (s.bandwidth*(2*(p:ℝ))^3)^2) ∨
      (β = 1 ∧ (1/(2*(p:ℝ))^3)^2 ≤ b))
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t))
    {D : ℝ} (hDrift : (∫ t in b..c, |meanDrift μ ξ s t (driftField s A hβ hτ hd t)|) ≤
      D*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A) :
    (∫ t in b..c, residual μ ξ s A hβ hτ hd t) ≤
      (4*regConstant+4*D)*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A := by
  have hu := Icc_subset_Icc hb (show c ≤ 1 by linarith)
  have hi := ((regError_continuous h s A hβ hτ hd).mono hu).intervalIntegrable_of_Icc (μ:=volume) hbc
  have hj := ((drift_continuous h s A hβ hτ hd).abs.mono hu).intervalIntegrable_of_Icc (μ:=volume) hbc
  unfold residual
  rw [intervalIntegral.integral_add (hi.const_mul 4) (hj.const_mul 4),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h1 : 1 ≤ dimensionLog p := log_exp_mul_nat_ge_one hp
  have hκ := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  have hh := regularization_integral h hp hg s hδ A hA hb hbc hc hβ hτ hd hr ha
  linarith only [hh,hDrift,mul_le_mul_of_nonneg_right h1
    (mul_nonneg regConstant_pos.le hκ)]

def LocalAndDrift (B c₀ d D : ℝ) : Prop :=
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
      (∫ t in b..c, |meanDrift μ ξ s t (driftField s A hβ hτ hd t)|) ≤
        D*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A

theorem estimates_of_drift {B c₀ d D : ℝ} (hB : 8 ≤ B)
    (hld : LocalAndDrift.{u} B c₀ d D) :
    LocalAndIntegral.{u} B c₀ d (4*regConstant + 4*D) := by
  intro Ω _ p n μ _ ξ δ h hp hu A hA s hs he hw g hg b c hb hbc hc β τ hβ hτ hr ha l hd hl
  obtain ⟨hlocal,hdrift⟩ :=
    hld μ ξ h hp hu A hA s hs he hw g hg b c hb hbc hc β τ hβ hτ hr ha l hd hl
  have hδ : δ ≤ s.bandwidth :=
    (le_mul_of_one_le_left h.delta_nonneg (by linarith : 1 ≤ B)).trans he
  have hdiag (j) : (A*A.transpose) j j = 1 := by rw [hA,hu]
  exact ⟨hlocal,residual_of_drift h hp hg s hδ A hdiag hb hbc hc hβ hτ hd hr ha hdrift⟩

def LocalDriftTarget : Prop :=
  ∃ B c d D : ℝ, 8 ≤ B ∧ 0 < c ∧ c ≤ 1 ∧ 0 < d ∧ d ≤ 1/9 ∧ 0 ≤ D ∧
    LocalAndDrift.{u} B c d D

theorem local_drift_to_H1 : LocalDriftTarget.{u} → H1Target.{u} := by
  rintro ⟨B,c,d,D,hB,hc,h1,hd,h9,hD,h⟩
  have h0 := regConstant_pos
  exact estimates_to_H1 ⟨B,c,d,4*regConstant+4*D,hB,hc,h1,hd,h9,by positivity,
    estimates_of_drift hB h⟩

theorem unrestricted_of_local_drift : LocalDriftTarget.{u} → UnrestrictedCLT.{u} :=
  fun h => unrestricted_of_H1 (local_drift_to_H1 h)

end SharpV9
