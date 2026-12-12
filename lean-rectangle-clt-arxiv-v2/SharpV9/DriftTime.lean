import SharpV9.InnerDrift
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The singular drift envelope is integrable even when b is zero.
A pointwise bound is needed only on the open time interval. -/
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


theorem drift_integral (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l b c C : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (hδ : δ ≤ s.bandwidth) (hC : 0 ≤ C)
    (hp : ∀ t ∈ Ioo b c, |meanDrift μ ξ s t (driftField s A hβ hτ hd t)| ≤
      C * (1/Real.sqrt t + δ/s.bandwidth)) :
    (∫ t in b..c, |meanDrift μ ξ s t (driftField s A hβ hτ hd t)|) ≤ 3*C := by
  have h1 : c ≤ 1 := by linarith
  have hu := Icc_subset_Icc hb h1
  have hi := ((drift_continuous h s A hβ hτ hd).abs.mono hu).intervalIntegrable_of_Icc
    (μ:=volume) hbc
  let f := fun t : ℝ => t ^ (-(1/2:ℝ))
  have hf : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hg := (hf.add (intervalIntegrable_const (c:=(1:ℝ)))).const_mul C
  have hsub := (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hg).mono_set hu)
  apply le_trans _ (show (∫ t in b..c, C*(f t+1)) ≤ 3*C from by
    apply (intervalIntegral.integral_mono_interval hb hbc h1 _ hg).trans
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hf intervalIntegrable_const,intervalIntegral.integral_const,
        sub_zero,one_smul,show (∫ t in (0:ℝ)..1, f t) = 2 by
          unfold f
          rw [integral_rpow (Or.inl (by norm_num : -(1:ℝ) < -(1/2:ℝ)))]
          norm_num]
      exact le_of_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg hC (add_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one))
  apply intervalIntegral.integral_mono_on_of_le_Ioo hbc hi hsub
  intro t ht
  have ht' := hb.trans_lt ht.1
  apply (hp t ht).trans
  apply mul_le_mul_of_nonneg_left _ hC
  unfold f
  rw [Real.rpow_neg ht'.le,←Real.sqrt_eq_rpow,one_div]
  exact add_le_add le_rfl ((div_le_one s.bandwidth_pos).mpr hδ)
end SharpV9
