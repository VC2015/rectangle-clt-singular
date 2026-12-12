import SharpV9.ConditionalLoss

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

def unifiedConstant := 4*fourthFactor*(4*Real.log 2)*36*36*intrinsicBoundaryConstant

theorem unifiedConstant_pos : 0 < unifiedConstant := by
  have h1 := fourthFactor_pos
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h3 := intrinsicBoundaryConstant_pos
  unfold unifiedConstant
  positivity

/-- A single bound on either interval. The sharper factor c^(1/4) also
vanishes when the interval shrinks to zero at the origin. -/
theorem fourth_integral (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i, corr A i i = 1) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    {β τ l : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) :
    (∫ t in b..c, regError μ ξ s A hβ hτ hd t) ≤
      unifiedConstant * intrinsicBoundaryCoefficient μ ξ A *
      (2*(p:ℝ)*Real.sqrt τ*c^(1/4:ℝ)) := by
  let C := fourthFactor*Real.sqrt τ*(2*(p:ℝ)*((4*Real.log 2)*densityFactor μ ξ A))
  have hC : 0 ≤ C := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have h3 := fourthFactor_pos
    unfold C densityFactor shellFactor
    positivity
  have hcont := (regError_continuous h s A hβ hτ hd).mono
    (Icc_subset_Icc hb (show c ≤ 1 by linarith))
  have hf : IntervalIntegrable (fun t : ℝ => t^(-(3/4:ℝ))) volume b c :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hbc (hcont.intervalIntegrable_of_Icc hbc)
    (hf.const_mul C) (fun t ht => (cs_error h hp hg s hδ A hA hβ hτ hd
      ⟨hb.trans_lt ht.1,ht.2.le.trans hc⟩ (ha t ⟨ht.1.le,ht.2.le⟩)).trans_eq
        (by unfold C; ring))).trans
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : -(1:ℝ) < -(3/4:ℝ))),
    show -(3/4:ℝ)+1 = 1/4 by norm_num]
  apply (mul_le_mul_of_nonneg_left (show (c^(1/4:ℝ)-b^(1/4:ℝ))/(1/4:ℝ) ≤
    4*c^(1/4:ℝ) by linarith [Real.rpow_nonneg hb (1/4:ℝ)]) hC).trans
  unfold C densityFactor shellFactor unifiedConstant
  exact le_of_eq (by ring)

theorem fourth_scale {m β τ c : ℝ} (hm : 1 ≤ m) (hτ : 0 < τ)
    (ht : β*τ = 1/m^60) (hc : 0 ≤ c) (hs : Real.sqrt c ≤ β*m^3) :
    m*Real.sqrt τ*c^(1/4:ℝ) ≤ 1 := by
  have hm' : 0 < m := by linarith
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,Real.sq_sqrt hτ.le,←Real.rpow_mul_natCast hc,
      show (1/4:ℝ)*↑(2:ℕ) = 1/2 by norm_num,←Real.sqrt_eq_rpow,one_pow]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m^2*τ)).trans
  rw [show m^2*τ*(β*m^3) = m^5*(β*τ) by ring,ht,←mul_div_assoc,mul_one,
    div_le_one (by positivity)]
  exact pow_le_pow_right₀ hm (by norm_num)

theorem unified_regularization (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    {β τ l : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hr : (β = s.bandwidth ∧ c ≤ (s.bandwidth*(2*(p:ℝ))^3)^2) ∨
      (β = 1 ∧ (1/(2*(p:ℝ))^3)^2 ≤ b))
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) :
    (∫ t in b..c, regError μ ξ s A hβ hτ hd t) ≤
      unifiedConstant * intrinsicBoundaryCoefficient μ ξ A := by
  have hu (i : Face p) : corr A i i = 1 := by
    cases hi : i.2 <;>
      simpa only [corr,Matrix.mul_apply,transpose_apply,factor_entry,normalDot,hi,Bool.false_eq_true,
        ite_true,ite_false,neg_mul_neg] using hA i.1
  have hm : 1 ≤ 2*(p:ℝ) := by
    have hx : (1:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hs : Real.sqrt c ≤ β*(2*(p:ℝ))^3 := by
    rcases hr with ⟨h1,h2⟩|⟨h1,_⟩
    · rw [h1]
      have hl := s.bandwidth_pos
      exact Real.sqrt_le_iff.mpr ⟨by positivity,h2⟩
    · rw [h1,one_mul]
      exact (Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ c ≤ 1^2 by constructor <;> linarith)).trans
        (one_le_pow₀ hm)
  have hκ := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  exact (fourth_integral h hp hg s hδ A hu hb hbc hc hβ hτ hd ha).trans
    (mul_le_of_le_one_right (mul_nonneg unifiedConstant_pos.le hκ)
      (fourth_scale hm hτ (ha b ⟨le_rfl,hbc⟩).2.2.1 (hb.trans hbc) hs))

end SharpV9
