import SharpV9.Simultaneous

/-! The diagonal pairs control the maximum with the same envelope.
We keep the geometric term separate from the two density terms. -/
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

theorem envelope_norm {v : Faces p} {L Z : ℝ} (hL : 1 ≤ L) (hZ : 0 ≤ Z)
    (hd : 0 ≤ δ) (hs : δ*L ≤ 1)
    (hv : ∀ j, |v j + v j| ≤ Z / Real.sqrt L * Real.sqrt (1+1) + 4*δ*Z) :
    ‖v‖ * Real.sqrt L ≤ 3*Z := by
  have hr : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hb : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have ha : Real.sqrt (1+1) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply (le_div_iff₀ hr).mp
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,le_div_iff₀ hr]
  have hi := mul_le_mul_of_nonneg_right (hv i) hr.le
  rw [←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),add_mul,
    mul_right_comm (Z / Real.sqrt L),div_mul_cancel₀ _ hr.ne'] at hi
  have h1 := (mul_le_mul_of_nonneg_left hb hd).trans hs
  linarith only [hi,mul_le_mul_of_nonneg_left ha hZ,mul_le_mul_of_nonneg_right h1 hZ]

theorem drift_budget {K R Z L t ℓ N M : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hd : 0 ≤ δ) (hL : 0 < L) (ht : 0 < t) (hl : 0 < ℓ)
    (hN : N*Real.sqrt L ≤ 3*Z)
    (hM : M ≤ R*K*Real.sqrt L / Real.sqrt t) :
    let C := (4*Real.log 2)*K
    C * (N * (2 * Real.sqrt L)) / Real.sqrt t +
      (Z / Real.sqrt L * M + 4*δ*Z*(C*(3/ℓ))) ≤
      Z*((R+48)*K*(1/Real.sqrt t + δ/ℓ)) := by
  intro C
  have hc : 0 ≤ C := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold C
    positivity
  have hc' : C ≤ 4*K := mul_le_mul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hK
  have hr := Real.sqrt_pos.mpr hL
  have hn : C * (N * (2 * Real.sqrt L)) / Real.sqrt t ≤ 24*K*Z / Real.sqrt t := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hN hc,mul_le_mul_of_nonneg_right hc' hZ]
  have hm : Z / Real.sqrt L * M ≤ Z*(R*K/Real.sqrt t) := by
    apply (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ Z/Real.sqrt L)).trans
    exact le_of_eq (by field_simp; ring)
  have hw := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ δ*Z/ℓ)
  have h1 : 0 ≤ K*Z/Real.sqrt t := by positivity
  have h2 : 0 ≤ R*K*Z*δ/ℓ := by positivity
  simp only [div_eq_mul_inv] at hn hm hw h1 h2 ⊢
  linarith only [hn,hm,hw,h1,h2]

def SmoothRidgeEstimate (R : ℝ) : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ (A : Matrix (Fin p) (Fin p) ℝ), (∀ i, corr A i i = 1) →
    ∀ (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ] {K t ℓ : ℝ},
    WindowBound ρ K → 0 ≤ K → 0 < t → 0 < ℓ →
    (∫ y, smoothRidge A ℓ t y ∂ρ) ≤ R*K*Real.sqrt (dimensionLog p)/Real.sqrt t
end SharpV9
