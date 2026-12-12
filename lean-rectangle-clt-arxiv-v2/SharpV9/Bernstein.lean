import SharpV9.InnerDrift
import Mathlib.Probability.Moments.Basic

/-! For Step 7 we bound a simultaneous envelope directly in expectation.
We first choose an exponential parameter separately for each signed pair. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

theorem small_exp {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X μ)
    (hs : Integrable (fun w => X w ^ 2) μ) (hz : (∫ w, X w ∂μ) = 0)
    {c : ℝ} (hb : ∀ᵐ w ∂μ, |c * X w| ≤ 1) :
    Integrable (fun w => Real.exp (c * X w)) μ ∧
    mgf X μ c ≤ Real.exp (c^2 * ∫ w, X w ^ 2 ∂μ) := by
  have he : Integrable (fun w => Real.exp (c * X w)) μ := by
    refine (integrable_const (Real.exp 1)).mono' (hm.const_mul c).exp.aestronglyMeasurable ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hw)
  refine ⟨he, ?_⟩
  have hh := integral_mono_ae he
    (((integrable_const (1:ℝ)).add (hi.const_mul c)).add (hs.const_mul (c^2))) (by
      filter_upwards [hb] with w hw
      simpa only [Pi.add_apply, mul_pow, add_assoc, add_comm,add_left_comm] using
        (show Real.exp (c * X w) ≤ 1 + c * X w + (c * X w)^2 by
          linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hw)).2]))
  rw [integral_add' ((integrable_const (1:ℝ)).add (hi.const_mul c)) (hs.const_mul (c^2)),
    integral_add' (integrable_const (1:ℝ)) (hi.const_mul c),integral_const_mul,integral_const_mul,
    hz,mul_zero,add_zero,integral_const,measureReal_univ_eq_one,one_smul] at hh
  unfold mgf
  exact hh.trans (by rw [add_comm]; exact Real.add_one_le_exp _)

theorem sum_exp {X : Fin n → Ω → ℝ} (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hs : ∀ i, Integrable (fun w => X i w ^ 2) μ) (hz : ∀ i, (∫ w, X i w ∂μ) = 0)
    {c : ℝ} (hb : ∀ i, ∀ᵐ w ∂μ, |c * X i w| ≤ 1) :
    Integrable (fun w => Real.exp (c * ∑ i, X i w)) μ ∧
    (∫ w, Real.exp (c * ∑ i, X i w) ∂μ) ≤ Real.exp (c^2 * ∑ i, ∫ w, X i w ^ 2 ∂μ) := by
  have he i := small_exp (hm i) (hi i) (hs i) (hz i) (hb i)
  constructor
  · simpa only [Finset.sum_apply] using hind.integrable_exp_mul_sum hm
      (s:=Finset.univ) (fun i _ => (he i).1)
  · simp_rw [← Finset.sum_apply]
    change mgf (∑ i, X i) μ c ≤ _
    rw [hind.mgf_sum hm,Finset.mul_sum,Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => integral_nonneg fun w => (Real.exp_pos _).le)
      (fun i _ => (he i).2)
end SharpV9
