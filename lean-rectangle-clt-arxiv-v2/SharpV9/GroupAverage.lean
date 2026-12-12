import SharpV9.DriftBudget
import SharpV9.DriftTime

/-! Averaging the two laws leaves a single geometric estimate in Step 7. -/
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

theorem group_drift_bound {R : ℝ} (hR : 0 ≤ R) (hridge : SmoothRidgeEstimate R)
    (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) (b : Bool)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (hs : shiftWidth s ≤ 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Ioc (0:ℝ) (1/2)) (ha : Admissible s.bandwidth β τ (noise A t)) :
    |groupDrift μ ξ s A hb ht hd t g b| ≤
      7*dimensionLog p*((R+48)*densityFactor μ ξ A*(1/Real.sqrt t + δ/s.bandwidth)) := by
  have htm : t ∈ Icc (0:ℝ) (1/2) := ⟨hm.1.le,hm.2⟩
  letI := group_probability h g (!b) htm
  have hw : s.bandwidth ≤ shiftWidth s :=
    le_mul_of_one_le_right s.bandwidth_pos.le (log_exp_mul_nat_ge_one hp)
  have hK : 0 ≤ densityFactor μ ξ A := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    unfold densityFactor shellFactor
    positivity
  obtain ⟨Z,_,hZ,hi,he,hv⟩ := group_envelope h hp hu A hA g b htm
  have hL : 1 ≤ dimensionLog p := log_exp_mul_nat_ge_one hp
  have hdiag : ∀ i, corr A i i = 1 := signed_unit hu A hA
  have hd0 := h.delta_nonneg
  have hℓ := s.bandwidth_pos
  let D := (R+48)*densityFactor μ ξ A*(1/Real.sqrt t + δ/s.bandwidth)
  unfold groupDrift
  rw [← Real.norm_eq_abs]
  apply le_trans _ (show (∫ x, Z x * D ∂groupLaw μ ξ t g b) ≤ 7*dimensionLog p*D by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right he (by unfold D; positivity))
  apply norm_integral_le_of_norm_le (hi.mul_const D)
  filter_upwards with x
  have hx := hZ x
  let ρ := displacedAt (groupLaw μ ξ t g (!b)) s A t β τ l hb ht hd x
  letI : IsProbabilityMeasure ρ := by unfold ρ displacedAt; infer_instance
  have hw' : WindowBound ρ (densityFactor μ ξ A) := by
    have hh := group_window h hp hg b htm A s
      (perturb_lipschitz (noise A t) s.bandwidth_pos hb ht hd)
      (s.bandwidth_pos.trans_le hw) (hδ.trans hw) (by norm_num : (0:ℝ) ≤ 7)
      (perturb_bound hp s.bandwidth_pos ha hd) x
    norm_num at hh
    exact hh
  have hn := envelope_norm (v:=signs x) hL hx hd0
    ((mul_le_mul_of_nonneg_right hδ (by linarith : 0 ≤ dimensionLog p)).trans hs)
    (fun j => by simpa only [hdiag] using hv x j j)
  rw [Real.norm_eq_abs]
  exact (group_inner_bound h hp hu hg b s hδ A hA hb ht hd hm ha x
    (by positivity : 0 ≤ 4*δ*Z x) (hv x)).trans
    (drift_budget hK hR hx hd0 (zero_lt_one.trans_le hL) hm.1 hℓ hn
      (hridge hp A hdiag ρ hw' hK hm.1 hℓ))

def driftConstant (R : ℝ) := 42*(R+48)*36*36*intrinsicBoundaryConstant

theorem integrated_drift_of_ridge {R : ℝ} (hR : 0 ≤ R) (hridge : SmoothRidgeEstimate R)
    (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (hs : shiftWidth s ≤ 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l b c : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) :
    (∫ t in b..c, |meanDrift μ ξ s t (driftField s A hβ hτ hd t)|) ≤
      driftConstant R*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A := by
  let C := 14*dimensionLog p*((R+48)*densityFactor μ ξ A)
  have hC : 0 ≤ C := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    have h2 : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
    unfold C densityFactor shellFactor
    positivity
  apply le_trans _ (show 3*C ≤ driftConstant R*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A
    by unfold C densityFactor shellFactor driftConstant; exact le_of_eq (by ring))
  apply drift_integral h s A hβ hτ hd hb hbc hc hδ hC
  intro t ht
  have hm : t ∈ Ioc (0:ℝ) (1/2) := ⟨hb.trans_lt ht.1,ht.2.le.trans hc⟩
  rw [group_drift_identity h g s A hβ hτ hd ⟨hm.1.le,hm.2⟩]
  have hh (a : Bool) := group_drift_bound hR hridge h hp hu hg a s hδ hs A hA hβ hτ hd hm
    (ha t ⟨ht.1.le,ht.2.le⟩)
  exact ((abs_add_le _ _).trans (add_le_add (hh true) (hh false))).trans_eq (by unfold C; ring)
end SharpV9
