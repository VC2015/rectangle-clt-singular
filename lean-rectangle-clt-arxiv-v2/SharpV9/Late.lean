import SharpV9.Moment

/-! On the second interval it is enough to have a uniform constant.
The room in the power 60 allows us to sum over both faces and
Gaussian coordinates before integrating in time. -/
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

theorem loss_of_moment {w a τ t N U : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hτ : 0 < τ) (hN : 0 ≤ N) (hU : 0 ≤ U)
    (h : t*a^2 ≤ w*(N*w+U)) :
    lossTerm w τ a ≤ (τ*N + U)/t := by
  rw [lossTerm,div_le_div_iff₀ (by positivity) ht]
  linarith only [mul_le_mul_of_nonneg_left h hτ.le,
    show 0 ≤ τ^2*N*w + U*w^2 from by positivity]

def lateConstant := 1 + 192*Real.exp (1/2)

theorem lateConstant_pos : 0 < lateConstant := by unfold lateConstant; positivity

theorem late_scale {m τ t : ℝ} (hm : 1 ≤ m) (hτ : τ = 1/m^60)
    (ht : (1/m^3)^2 ≤ t) :
    (τ*m^12 + (24/m^12)*(8*Real.exp (1/2)*m^3))/t ≤ lateConstant/m^2 := by
  have hp := zero_lt_one.trans_le hm
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [div_le_iff₀ ht']
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show 0 ≤ lateConstant/m^2 from
    div_nonneg lateConstant_pos.le (sq_nonneg _)))
  have he : m^8*(τ*m^12 + (24/m^12)*(8*Real.exp (1/2)*m^3)) =
      1/m^40 + (192*Real.exp (1/2))/m := by
    rw [hτ]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < m^8 by positivity)
  rw [he,show m^8*(lateConstant/m^2*(1/m^3)^2) = lateConstant by field_simp; ring]
  exact add_le_add (div_le_self zero_le_one (one_le_pow₀ hm))
    (div_le_self (by positivity) hm)

theorem late_face (A : Matrix (Fin p) (Fin p) ℝ) (hp : 1 ≤ p) {t ℓ τ : ℝ}
    (hl : 0 < ℓ) (ha : Admissible ℓ 1 τ (noise A t))
    (ht : (1/(2*(p:ℝ))^3)^2 ≤ t) (y : Faces p) (i : Face p) (j : Fin p) :
    lossTerm (faceDensity ℓ (noise A t) y i) τ
      ((faceHessian ℓ (noise A t) y * factor A) i j) ≤ lateConstant/(2*(p:ℝ))^2 := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hm : 1 ≤ 2*(p:ℝ) := by linarith
  have hτ : τ = 1/(2*(p:ℝ))^60 := by simpa only [one_mul] using ha.2.2.1
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hh := tilted_moment A hl ha (show 0 < (2*(p:ℝ))^12 by positivity) y i j
  rw [gaussWeight_stein A t hl y i j,mul_pow,Real.sq_sqrt ht'.le] at hh
  exact (loss_of_moment (density_strict _ hl _ _) ht' ha.2.1 (by positivity)
    (by positivity) hh).trans (late_scale hm hτ ht)

theorem late_mask (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hp : 1 ≤ p) {τ l t : ℝ} (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (ha : Admissible s.bandwidth 1 τ (noise A t))
    (hm : (1/(2*(p:ℝ))^3)^2 ≤ t) (z : Vector p) (v : ℝ) :
    maskLoss s A zero_lt_one ht hd t z v ≤ lateConstant := by
  let y := solvedAt A s.bandwidth_pos zero_lt_one ht hd t (maskInput s t z v)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => late_face A hp s.bandwidth_pos ha hm y i j))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hh := lateConstant_pos
  have he : (p:ℝ)*2*(p*(lateConstant/(2*(p:ℝ))^2)) = lateConstant/2 := by
    field_simp
    ring
  exact he.le.trans (by linarith)

theorem late_error (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hp : 1 ≤ p) {τ l t : ℝ} (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (ha : Admissible s.bandwidth 1 τ (noise A t))
    (hm : (1/(2*(p:ℝ))^3)^2 ≤ t) (hu : t ≤ 1) :
    regError μ ξ s A zero_lt_one ht hd t ≤ lateConstant := by
  have ht' : 0 ≤ t := (sq_nonneg _).trans hm
  rw [regError_eq h]
  calc
    _ ≤ ∑ m : Kane.Cube n, Kane.maskWeight (thinningProbability t) m * lateConstant := by
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ (Kane.maskWeight_nonneg
        (thinningProbability_nonneg hu) (thinningProbability_le_one ht') m)
      have hi : ∀ᵐ r ∂μ.prod unitShift,
          0 ≤ maskLoss s A zero_lt_one ht hd t (maskObservationSum ξ m r.1) r.2 := by
        filter_upwards with r
        exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
          lossTerm_nonneg (density_strict _ s.bandwidth_pos _ _) ht _))
      have he := integral_mono_of_nonneg hi (integrable_const lateConstant)
        (ae_of_all _ fun _ => late_mask s A hp ht hd ha hm _ _)
      rw [integral_const,measureReal_univ_eq_one,one_smul] at he
      exact he
    _ = _ := by rw [←Finset.sum_mul,Kane.maskWeight_sum,one_mul]

theorem late_integral (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hp : 1 ≤ p) {τ l b c : ℝ} (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hb : (1/(2*(p:ℝ))^3)^2 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth 1 τ (noise A t)) :
    (∫ t in b..c, regError μ ξ s A zero_lt_one ht hd t) ≤
      lateConstant * intrinsicBoundaryCoefficient μ ξ A := by
  have h0 := (sq_nonneg _).trans hb
  have h1 : c ≤ 1 := by linarith
  have hcont := (regError_continuous h s A zero_lt_one ht hd).mono (Icc_subset_Icc h0 h1)
  apply (intervalIntegral.integral_mono_on hbc (hcont.intervalIntegrable_of_Icc hbc)
    (intervalIntegrable_const (c:=lateConstant))
    (fun t htm => late_error h s A hp ht hd (ha t htm) (hb.trans htm.1) (htm.2.trans h1))).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [one_le_intrinsicBoundaryCoefficient μ ξ A hp])
    lateConstant_pos.le

end SharpV9
