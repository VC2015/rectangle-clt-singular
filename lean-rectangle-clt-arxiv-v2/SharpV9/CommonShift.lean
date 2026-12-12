import SharpV9.Seed

/-! Appendix H, Step 2. Introduce a common uniform shift for the actual
interpolation law. The v1 shell bound already applies after Gaussian
convolution. We only need the conditional version later for the drift. -/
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

theorem shift_probability (ν : Measure (Vector p)) [IsProbabilityMeasure ν]
    {K κ : ℝ} (hc : IntrinsicRectangleConcentration ν K δ κ)
    (s : FaceSmoother p) {B a : ℝ} (hB : 0 < B) (ha : a ∈ Icc 0 B) :
    |(∫ y, (s.shiftOffsets a).F y ∂ν) - ∫ y, s.F y ∂ν| ≤ K*κ*(B+δ) := by
  have hdiff (r : FaceSmoother p) :
      |ν.real {x | (r.shiftOffsets a).Inside x} - ν.real {x | r.Inside x}| ≤ K*κ*(B+δ) := by
    have hsub : {x | r.Inside x} ⊆ {x | (r.shiftOffsets a).Inside x} := by
      intro x hx
      exact (r.shiftOffsets_Inside_iff a x).2 fun f hf => (hx f hf).trans ha.1
    rw [← measureReal_diff hsub r.measurableSet_Inside,abs_of_nonneg measureReal_nonneg]
    apply le_trans _ (hc r 0 B hB)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    rw [mem_setOf_eq,add_zero]
    refine ⟨?_,?_⟩
    · intro f hf
      exact sub_le_iff_le_add'.mp (((r.shiftOffsets_Inside_iff a x).1 hx.1 f hf).trans ha.2)
    · intro hneg
      apply hx.2
      intro f hf
      have hy := hneg f hf
      unfold FaceSmoother.faceScore
      linarith
  let M := K*κ*(B+δ)
  rw [(s.shiftOffsets a).integral_F_eq_randomRectangle_average,
    s.integral_F_eq_randomRectangle_average,
    ← integral_sub ((s.shiftOffsets a).integrable_randomRectangle_probability ν)
      (s.integrable_randomRectangle_probability ν),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_ae
    (((s.shiftOffsets a).integrable_randomRectangle_probability ν).sub
      (s.integrable_randomRectangle_probability ν)).norm
    (integrable_const M) (ae_of_all _ fun e => by
      simpa only [M,Pi.sub_apply, Real.norm_eq_abs,FaceSmoother.shiftOffsets_randomRectangle]
        using hdiff (s.randomRectangle e))
  simpa only [Pi.sub_apply,integral_const,measureReal_univ_eq_one,one_smul] using h

theorem continuous_shift_probability (ν : Measure (Vector p)) [IsProbabilityMeasure ν]
    (s : FaceSmoother p) (B : ℝ) :
    Continuous (fun v => ∫ y, (s.shiftOffsets (B*v)).F y ∂ν) := by
  rw [continuous_iff_continuousOn_univ]
  apply continuousOn_of_dominated (bound := fun _ => (1:ℝ))
  · exact fun v _ => (s.shiftOffsets (B*v)).continuous_F.aestronglyMeasurable
  · exact fun v _ => ae_of_all _ (s.shiftOffsets (B*v)).norm_F_le_one
  · exact integrable_const _
  · apply ae_of_all
    intro y
    simp_rw [FaceSmoother.shiftOffsets_F]
    apply Continuous.continuousOn
    have hh := (s.weights y).T_nonneg
    exact continuous_const.div (continuous_const.add
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg.div_const _)).mul
        continuous_const)) (fun v => by dsimp; positivity)

def shiftWidth (s : FaceSmoother p) := s.bandwidth * dimensionLog p

def shiftedPath (s : FaceSmoother p) (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, fixedPath (s.shiftOffsets (shiftWidth s*v)) μ ξ A t

theorem shift_cost (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (s : FaceSmoother p) (hd : δ ≤ s.bandwidth) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |shiftedPath s μ ξ A t - fixedPath s μ ξ A t| ≤
      2*intrinsicBoundaryConstant*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p := by
  letI := interpolationLaw_isProbability μ ξ h.measurable A t ht.1 ht.2
  let ν := interpolationLaw μ ξ A t
  let B := shiftWidth s
  let κ := intrinsicBoundaryCoefficient μ ξ A
  let P := fun v => fixedPath (s.shiftOffsets (B*v)) μ ξ A t
  let Q := fixedPath s μ ξ A t
  have hL : 1 ≤ dimensionLog p := log_exp_mul_nat_ge_one hp
  have hw : s.bandwidth ≤ B := le_mul_of_one_le_right s.bandwidth_pos.le hL
  have hB := s.bandwidth_pos.trans_le hw
  have hi : IntervalIntegrable P volume 0 1 :=
    (continuous_shift_probability ν s B).intervalIntegrable 0 1
  have hbound (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      |P v-Q| ≤ intrinsicBoundaryConstant*κ*(B+δ) :=
    shift_probability ν (fixed_concentration h hp hu A hA ht) s hB
      ⟨mul_nonneg hB.le hv.1,mul_le_of_le_one_right hB.le hv.2⟩
  have he : shiftedPath s μ ξ A t - fixedPath s μ ξ A t = ∫ v in (0:ℝ)..1, P v-Q := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
    simp only [sub_zero,one_smul]
    rfl
  rw [he]
  have hκ := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  have h0 := intrinsicBoundaryConstant_pos
  apply (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) zero_le_one).trans
  apply le_trans (intervalIntegral.integral_mono_on zero_le_one
    (hi.sub intervalIntegrable_const).abs intervalIntegrable_const hbound)
  rw [intervalIntegral.integral_const,sub_zero,one_smul]
  have hm := mul_le_mul_of_nonneg_left (hd.trans hw) (mul_nonneg h0.le hκ)
  dsimp only [κ,B,shiftWidth] at *
  linarith only [hm]

theorem unshift (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (s : FaceSmoother p) (hd : δ ≤ s.bandwidth) {b c D : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hs : |shiftedPath s μ ξ A c-shiftedPath s μ ξ A b| ≤
      D*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p) :
    |fixedPath s μ ξ A c-fixedPath s μ ξ A b| ≤
      (D+4*intrinsicBoundaryConstant)*s.bandwidth*intrinsicBoundaryCoefficient μ ξ A*dimensionLog p := by
  have h1 := abs_le.mp (shift_cost h hp hu A hA s hd hb)
  have h2 := abs_le.mp (shift_cost h hp hu A hA s hd hc)
  have h3 := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith only [h1.1,h2.2,h3.1], by linarith only [h1.2,h2.1,h3.2]⟩
end SharpV9
