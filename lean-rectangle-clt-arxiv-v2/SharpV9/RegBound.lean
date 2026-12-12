import SharpV9.EarlyMean

/-! A single dimension-free constant controls the integrated
regularization loss for the two time ranges of Proposition H.1. -/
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


def earlyConstant :=
  72*Real.exp (1/2)*(4*Real.log 2)*36*36*intrinsicBoundaryConstant

def regConstant := earlyConstant + lateConstant

theorem earlyConstant_pos : 0 < earlyConstant := by
  have h := intrinsicBoundaryConstant_pos
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold earlyConstant
  positivity

theorem regConstant_pos : 0 < regConstant := add_pos earlyConstant_pos lateConstant_pos

theorem early_integral (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    {τ l : ℝ} (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hs : c ≤ timeScale p s.bandwidth)
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth s.bandwidth τ (noise A t)) :
    (∫ t in b..c, regError μ ξ s A s.bandwidth_pos ht hd t) ≤
      earlyConstant * intrinsicBoundaryCoefficient μ ξ A := by
  let R := earlyFactor p s.bandwidth * ((4*Real.log 2)*densityFactor μ ξ A)
  have hcont := (regError_continuous h s A s.bandwidth_pos ht hd).mono
    (Icc_subset_Icc hb (show c ≤ 1 by linarith))
  apply (intervalIntegral.integral_mono_on hbc (hcont.intervalIntegrable_of_Icc hbc)
    (intervalIntegrable_const (c:=R))
    (fun t htm => early_error h hp hg s hδ A hA ht hd
      ⟨hb.trans htm.1,htm.2.trans hc⟩ (ha t htm) (htm.2.trans hs))).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hS := timeScale_pos hp s.bandwidth_pos
  have hR : 0 ≤ R := by
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    have h0 := intrinsicBoundaryConstant_pos
    unfold R earlyFactor densityFactor shellFactor
    positivity
  apply (mul_le_mul_of_nonneg_right (show c-b ≤ timeScale p s.bandwidth by linarith) hR).trans
  apply le_of_eq
  unfold R earlyFactor densityFactor shellFactor earlyConstant
  rw [←mul_assoc,mul_div_cancel₀ _ hS.ne']
  ring

theorem regularization_integral (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    {β τ l : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hr : (β = s.bandwidth ∧ c ≤ (s.bandwidth*(2*(p:ℝ))^3)^2) ∨
      (β = 1 ∧ (1/(2*(p:ℝ))^3)^2 ≤ b))
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) :
    (∫ t in b..c, regError μ ξ s A hβ hτ hd t) ≤
      regConstant * intrinsicBoundaryCoefficient μ ξ A := by
  have hκ := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  rcases hr with ⟨rfl,hs⟩ | ⟨rfl,hs⟩
  · exact (early_integral h hp hg s hδ A hA hb hbc hc hτ hd hs ha).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right lateConstant_pos.le) hκ)
  · exact (late_integral h s A hp hτ hd hs hbc hc ha).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left earlyConstant_pos.le) hκ)

end SharpV9
