import SharpV9.Regular

/-! Proposition H.1, Step 6. Choose one variance partition and one
regularization for the interval. The three bounds below hold jointly
for every time, either sign of the perturbation and either fixed group.
Writing probabilities as integrals over the complementary group avoids
choosing versions of conditional distributions. -/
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


def displacedAt (ν : Measure (Vector p)) (s : FaceSmoother p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t β τ l : ℝ)
    (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (x : Vector p) :=
  displacedLaw ν s (perturb_lipschitz (noise A t) s.bandwidth_pos hb ht hd) (shiftWidth s) x

def densityFactor (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (A : Matrix (Fin p) (Fin p) ℝ) := 36*shellFactor μ ξ A

theorem interval_density (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (s : FaceSmoother p) (hd : 8*δ ≤ s.bandwidth) (hs : shiftWidth s ≤ 1)
    {b c : ℝ} (hb : 0 ≤ b) (hc : c ≤ 1/2)
    (ho : c ≤ (s.bandwidth*(2*(p:ℝ))^3)^2 ∨ (1/(2*(p:ℝ))^3)^2 ≤ b) :
    ∃ (g : Fin n → Bool) (β τ : ℝ), Balanced μ ξ g ∧
      ((β = s.bandwidth ∧ c ≤ (s.bandwidth*(2*(p:ℝ))^3)^2) ∨
       (β = 1 ∧ (1/(2*(p:ℝ))^3)^2 ≤ b)) ∧
      ∀ t ∈ Icc b c, ∃ ha : Admissible s.bandwidth β τ (noise A t),
      ∀ (l : ℝ) (hl : |l| ≤ s.bandwidth/9) (k : Bool) (x : Vector p),
      let ρ := displacedAt (groupLaw μ ξ t g (!k)) s A t β τ l ha.1 ha.2.1 hl x
      WindowBound ρ (densityFactor μ ξ A) ∧
      (∀ z, (∫ y, ∑ i, weight s.bandwidth (y+z) i ∂ρ) ≤
        (4*Real.log 2)*densityFactor μ ξ A) ∧
      (∫ y, totalDensity s.bandwidth (noise A t) y ∂ρ) ≤
        (4*Real.log 2)*densityFactor μ ξ A := by
  have hL : 1 ≤ dimensionLog p := log_exp_mul_nat_ge_one hp
  have hw : s.bandwidth ≤ shiftWidth s := le_mul_of_one_le_right s.bandwidth_pos.le hL
  have hδ := h.delta_nonneg
  have hsmall : δ^2*dimensionLog p ≤ 1/36 := by
    have h1 : 8*δ * dimensionLog p ≤ 1 :=
      (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hL)).trans hs
    have h2 := (hd.trans hw).trans hs
    nlinarith only [mul_le_mul h2 h1 (mul_nonneg (by positivity) (zero_le_one.trans hL))
      zero_le_one]
  obtain ⟨g,hg⟩ := actual_partition h hp hu hsmall
  obtain ⟨β,τ,hr,ha⟩ := regularize_interval hp A (by rw [hA]; exact hu) s.bandwidth_pos ho
  refine ⟨g,β,τ,hg,hr,?_⟩
  intro t ht
  have htime : t ∈ Icc (0:ℝ) (1/2) := ⟨hb.trans ht.1,ht.2.trans hc⟩
  have hreg := ha t ht
  refine ⟨hreg,?_⟩
  intro l hl k x
  letI := group_probability h g (!k) htime
  let ρ := displacedAt (groupLaw μ ξ t g (!k)) s A t β τ l hreg.1 hreg.2.1 hl x
  letI : IsProbabilityMeasure ρ := by unfold ρ displacedAt; infer_instance
  have hB := s.bandwidth_pos.trans_le hw
  have hwin : WindowBound ρ (densityFactor μ ξ A) := by
    have hr' := group_window h hp hg k htime A s
      (perturb_lipschitz (noise A t) s.bandwidth_pos hreg.1 hreg.2.1 hl)
      hB (by linarith) (by norm_num : (0:ℝ) ≤ 7)
      (perturb_bound hp s.bandwidth_pos hreg hl) x
    norm_num at hr'
    exact hr'
  refine ⟨hwin,fun z => ?_,window_density ρ _ hwin s.bandwidth_pos⟩
  simp only [weight_sum]
  exact window_rate ρ hwin s.bandwidth_pos z
end SharpV9
