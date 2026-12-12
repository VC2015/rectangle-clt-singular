import SharpV9.AbsoluteGroup

/-! The expected absolute drift is continuous under the finite mask mixture, including at zero. -/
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


theorem absolute_continuous (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    ContinuousOn (absoluteDrift μ ξ s A hb ht hd) (Icc (0:ℝ) 1) := by
  let F (t) (z : Vector p) (v : ℝ) := rowSlope (pullRows s t (driftField s A hb ht hd t)) z v z
  have hc : Continuous (fun r : ℝ × Vector p × ℝ =>
      pullRows s r.1 (driftField s A hb ht hd r.1) r.2.1 r.2.2) :=
    compose_time (f:=fun u => totalGradient s.bandwidth (noise A u))
      (totalGradient_continuous A s.bandwidth_pos) (mask_solution_continuous s A hb ht hd)
  have hv : Continuous (fun r : ℝ × Vector p × ℝ => signs r.2.1) :=
    signs_continuous.comp (continuous_fst.comp continuous_snd)
  have hf : Continuous (fun r : ℝ × Vector p × ℝ => F r.1 r.2.1 r.2.2) := by
    apply continuous_finset_sum
    intro j _
    have h1 := (continuous_apply j).comp hc
    have h2 := (continuous_apply j).comp hv
    exact h1.mul h2

  let D := fun t z a => |driftScalar s A hb ht hd t (thinningScale t • z) (thinningScale t • z) a|
  have ha : Continuous thinningScale := continuous_const.add continuous_id
  have hd' : Continuous (fun r : ℝ × Vector p × ℝ => D r.1 r.2.1 r.2.2) := by
    have he : (fun r : ℝ × Vector p × ℝ => D r.1 r.2.1 r.2.2) =
        fun r => |thinningScale r.1 * F r.1 r.2.1 r.2.2| := by
      funext r
      unfold D driftScalar driftDot F rowSlope pullRows maskInput
      rw [signs_smul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [he]
    exact ((ha.comp continuous_fst).mul hf).abs
  apply (selector_continuous h (g:=D) hd').congr
  intro t hm
  have hl := s.bandwidth_pos
  have hD := diagonal_measurable (D:=absShift s A hb ht hd t) (absShift_measurable s A hb ht hd t)
  rw [absoluteDrift,raw_linear h hm hD (C:=3/s.bandwidth^2) (by positivity)
    (fun x => absShift_bound s A hb ht hd t x x),selectorValue]
  apply Finset.sum_congr rfl
  intro m _
  rw [maskMean,integral_prod _ (mask_integrable h m (g:=D) hd' t)]
  rfl

theorem absolute_integral (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l b c C : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (hδ : δ ≤ s.bandwidth) (hC : 0 ≤ C)
    (hp : ∀ t ∈ Ioo b c, absoluteDrift μ ξ s A hβ hτ hd t ≤
      C * (1/Real.sqrt t + δ/s.bandwidth)) :
    (∫ t in b..c, absoluteDrift μ ξ s A hβ hτ hd t) ≤ 3*C := by
  have h1 : c ≤ 1 := by linarith
  have hu := Icc_subset_Icc hb h1
  have hi := ((absolute_continuous h s A hβ hτ hd).mono hu).intervalIntegrable_of_Icc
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
theorem integrated_absolute_drift
    (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth) (hs : shiftWidth s ≤ 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l b c : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (ha : ∀ t ∈ Icc b c, Admissible s.bandwidth β τ (noise A t)) :
    (∫ t in b..c, absoluteDrift μ ξ s A hβ hτ hd t) ≤
      driftConstant ridgeConstant*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A := by
  have hR := ridgeConstant_pos.le
  let C := 14*dimensionLog p*((ridgeConstant+48)*densityFactor μ ξ A)
  have hC : 0 ≤ C := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    have h2 : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
    unfold C densityFactor shellFactor
    positivity
  apply le_trans _ (show 3*C ≤ driftConstant ridgeConstant*dimensionLog p*intrinsicBoundaryCoefficient μ ξ A
    by unfold C densityFactor shellFactor driftConstant; exact le_of_eq (by ring))
  apply absolute_integral h s A hβ hτ hd hb hbc hc hδ hC
  intro t ht
  have hm : t ∈ Ioc (0:ℝ) (1/2) := ⟨hb.trans_lt ht.1,ht.2.le.trans hc⟩
  apply (group_absolute_split h g s A hβ hτ hd ⟨hm.1.le,hm.2⟩).trans
  have hh (a : Bool) := group_absolute_bound hR smooth_ridge_estimate h hp hu hg a s hδ hs A hA hβ hτ hd hm
    (ha t ⟨ht.1.le,ht.2.le⟩)
  exact (add_le_add (hh true) (hh false)).trans_eq (by unfold C; ring)

end SharpV9
