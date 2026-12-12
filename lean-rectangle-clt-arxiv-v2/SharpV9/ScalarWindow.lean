import SharpV9.ScalarDecay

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

theorem oneFace_average (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {K : ℝ} (h : ∀ a w : ℝ, 0 < w → ρ.real (Icc a (a+w)) ≤ K*w)
    {ℓ : ℝ} (hl : 0 < ℓ) (x : ℝ) :
    (∫ s, oneFace ℓ (x+s) ∂ρ) ≤ (4*Real.log 2)*K := by
  letI : IsProbabilityMeasure (ρ.map duplicate) :=
    isProbabilityMeasure_map duplicate_continuous.measurable.aemeasurable
  have hw : WindowBound (ρ.map duplicate) K := by
    intro a w hw
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    rw [Measure.real,Measure.map_apply duplicate_continuous.measurable (window_measurable _ _)]
    apply le_trans _ (h (a j) w hw)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro s ⟨hu,k,hk⟩
    have hj' : s-a j ≤ w := hu j
    change 0 ≤ s-a k at hk
    exact ⟨by linarith [hj k (Finset.mem_univ _)],by linarith⟩
  let z := duplicate (x-ℓ*Real.log 2)
  have hh := window_rate _ hw hl z
  rw [integral_map duplicate_continuous.measurable.aemeasurable
    (show Continuous (fun y => rateSum ℓ (y+z)) from (rate_continuous ℓ).comp (continuous_id.add continuous_const)).aestronglyMeasurable] at hh
  apply le_trans _ hh
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with s
  change rateSum ℓ (duplicate (x+s-ℓ*Real.log 2)) = rateSum ℓ (duplicate s + z)
  congr 1
  funext j
  change x+s-ℓ*Real.log 2 = s+(x-ℓ*Real.log 2)
  ring

theorem coordinate_window (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ]
    {K : ℝ} (h : WindowBound ρ K) (i : Face p) (a w : ℝ) (hw : 0 < w) :
    (ρ.map (fun y => y i)).real (Icc a (a+w)) ≤ K*w := by
  let S (n : ℕ) : Set (Faces p) := {y | y i ∈ Icc a (a+w) ∧ ‖y‖ ≤ n}
  have hs : Monotone S := by
    intro n m hn y hy
    exact ⟨hy.1,hy.2.trans (by exact_mod_cast hn)⟩
  have hu : (fun y : Faces p => y i) ⁻¹' Icc a (a+w) = ⋃ n, S n := by
    ext y
    simp only [mem_preimage,mem_iUnion,S,mem_setOf_eq]
    exact ⟨fun hy => (exists_nat_ge ‖y‖).imp (fun _ hn => ⟨hy,hn⟩),fun ⟨_,hy,_⟩ => hy⟩
  have hk : 0 ≤ K*w := (measureReal_nonneg).trans (h 0 w hw)
  rw [Measure.real,Measure.map_apply (measurable_pi_apply _) measurableSet_Icc,hu]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top _).trans (ENNReal.toReal_ofReal hk).le
  rw [hs.measure_iUnion]
  apply iSup_le
  intro n
  let z : Faces p := fun j => if j=i then a else n
  have hsub : S n ⊆ window z w := by
    intro y hy
    refine ⟨fun j => ?_,i,by simpa [z] using sub_nonneg.mpr hy.1.1⟩
    by_cases he : j=i
    · subst j; simpa [z] using (show y i-a ≤ w by linarith [hy.1.2])
    · have hh : y j ≤ ‖y‖ := (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j)
      simp only [z,if_neg he]
      linarith [hy.2]
  have h1 := ((measureReal_mono hsub (measure_ne_top _ _)).trans (h z w hw))
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top ρ (S n))] using
    ENNReal.ofReal_le_ofReal h1

theorem normal_four_window {r : ℝ} (hr : 0 < r) (a w : ℝ) (hw : 0 < w) :
    ((gaussianReal 0 4).map (fun z => r*z)).real (Icc a (a+w)) ≤ (1/r)*w := by
  have hd (x : ℝ) : gaussianPDFReal 0 4 x ≤ 1 := by
    have hs : (1:ℝ) ≤ Real.sqrt (2 * Real.pi * 4) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
    have hi := (inv_le_one₀ (zero_lt_one.trans_le hs)).mpr hs
    simp only [gaussianPDFReal,NNReal.coe_ofNat,sub_zero]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ (Real.sqrt (2*Real.pi*4))⁻¹)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans hi
  let D := Icc (a/r) ((a+w)/r)
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (μ:=volume) (f:=gaussianPDFReal 0 4) (C:=1) (s:=D) isCompact_Icc.measure_lt_top
    (fun x _ => by simpa only [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg 0 4 x)]
                     using hd x)
  have hi : 0 ≤ ∫ x in D, gaussianPDFReal 0 4 x := integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ x)
  rw [Real.norm_eq_abs,abs_of_nonneg hi,one_mul] at hnorm
  have he : (fun z => r*z) ⁻¹' Icc a (a+w) = D := by
    ext z
    simp only [mem_preimage,mem_Icc,D,div_le_iff₀ hr,le_div_iff₀ hr,mul_comm r]
  rw [Measure.real,Measure.map_apply (show Measurable (fun z : ℝ => r*z) from measurable_const.mul measurable_id) measurableSet_Icc,
    he,gaussianReal_apply_eq_integral 0 (by norm_num : (4:ℝ≥0) ≠ 0),ENNReal.toReal_ofReal hi]
  apply hnorm.trans
  unfold D
  rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hr.le)]
  exact le_of_eq (by ring)

end SharpV9
