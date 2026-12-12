import SharpV9.CommonShift

/-! A single statement on the uniformly shifted, unseeded process now suffices
for the original theorem. The change of bandwidth costs at most a factor two. -/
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

def ShiftedComparison (B c D : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Fin n → Ω → Vector p)
    {δ : ℝ}, BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
    (∀ j, covariance μ (sumVector ξ) j j = 1) →
    ∀ A : Matrix (Fin p) (Fin p) ℝ, A*A.transpose = covariance μ (sumVector ξ) →
    ∀ s : FaceSmoother p, s.faces = Finset.univ →
    B*δ ≤ s.bandwidth → s.bandwidth*dimensionLog p ≤ c →
    OuterIncrements (shiftedPath s μ ξ A) s.bandwidth ((2*(p:ℝ))^3)
      (D*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p)

theorem seed_scale {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L) (hs : h*L ≤ 1) :
    h * seededNormalization (L*h^2) ≤ 2*h := by
  have h1 := le_mul_of_one_le_right hh.le hL
  have he : L*h^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  have hn : seededNormalization (L*h^2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left hn hh.le

theorem H1_of_shifted {B c D : ℝ} (hB : 8 ≤ B) (hD : 0 ≤ D)
    (core : ShiftedComparison.{u} B c D) :
    EntropyIncrement.{u} B (min 1 (c/2)) (2*(D+4*intrinsicBoundaryConstant)) := by
  intro Ω _ p n μ _ ξ δ h hp hu A hA s hf hb hs
  let L := dimensionLog p
  let ε := L*s.bandwidth^2
  let w := (2*(p:ℝ))^3
  have hL : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hL0 := zero_lt_one.trans_le hL
  have he : 0 ≤ ε := by dsimp only [ε]; positivity
  apply unseed h.measurable s A he
  intro z
  let f := relocate (seededRescaledSmoother s ε he) z
  have h1 : s.bandwidth ≤ f.bandwidth := seededRescaledSmoother_bandwidth_ge s he
  have h2 : f.bandwidth ≤ 2*s.bandwidth := by
    change (seededRescaledSmoother s ε he).bandwidth ≤ _
    rw [seededRescaledSmoother_bandwidth]
    exact seed_scale s.bandwidth_pos hL (hs.trans (min_le_left _ _))
  have h3 : f.bandwidth * L ≤ c := by
    linarith only [mul_le_mul_of_nonneg_right h2 hL0.le,hs.trans (min_le_right _ _)]
  have hd : δ ≤ f.bandwidth :=
    (le_mul_of_one_le_left h.delta_nonneg (by linarith : 1 ≤ B)).trans (hb.trans h1)
  have hcore := core μ ξ h hp hu A hA f hf (hb.trans h1) h3
  intro b v h0 hbv hv br
  have hbr : v ≤ (f.bandwidth*w)^2 ∨ (1/w)^2 ≤ b := by
    rcases br with e|e
    · left
      apply e.trans
      have hp0 := s.bandwidth_pos
      have hw : 0 ≤ w := by dsimp only [w]; positivity
      change (s.bandwidth*w)^2 ≤ _
      gcongr
    · exact Or.inr e
  have hh := unshift h hp hu A hA f hd (b:=b) (c:=v)
    ⟨h0,by linarith⟩ ⟨by linarith,by linarith⟩ (hcore b v h0 hbv hv hbr)
  apply hh.trans
  have hk := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  have h0' := intrinsicBoundaryConstant_pos
  have hh' := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (D+4*intrinsicBoundaryConstant)*intrinsicBoundaryCoefficient μ ξ A*L by positivity)
  dsimp only [L] at hh'
  linarith only [hh']

def ShiftedTarget : Prop :=
  ∃ B c D : ℝ, 8 ≤ B ∧ 0 < c ∧ 0 ≤ D ∧ ShiftedComparison.{u} B c D

theorem shifted_to_H1 : ShiftedTarget.{u} → H1Target.{u} := by
  rintro ⟨B,c,D,hB,hc,hD,h⟩
  have h0 := intrinsicBoundaryConstant_pos
  exact ⟨B,min 1 (c/2),2*(D+4*intrinsicBoundaryConstant),hB,
    lt_min zero_lt_one (by positivity), by positivity, H1_of_shifted hB hD h⟩

theorem unrestricted_of_shifted : ShiftedTarget.{u} → UnrestrictedCLT.{u} :=
  fun h => unrestricted_of_H1 (shifted_to_H1 h)
end SharpV9
