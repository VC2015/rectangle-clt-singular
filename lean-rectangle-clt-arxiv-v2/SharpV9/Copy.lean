import SharpV9.Covariance

/-! Integration of a quadratic comparison over independent copies.
All copied rows are evaluated against the same two matrices. -/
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

open Matrix FaceSmoother

theorem copy_trace_bound (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (H K : Matrix (Face p) (Face p) ℝ) (B σ : ℝ) (hσ : |σ| ≤ 1)
    (f : Fin n → Vector p → ℝ) (hf : ∀ i, Continuous (f i))
    (he : ∀ i u, ‖u‖ ≤ δ →
      |f i u + quad H (signs u)/2| ≤ B * quad K (signs u)) :
    σ*((∑ i, ∫ ω, f i (ξ i ω) ∂μ) + (factor A*(factor A).transpose * H).trace/2) ≤
      B * (factor A*(factor A).transpose * K).trace := by
  rw [←common_trace h A hA H,←common_trace h A hA K,Finset.sum_div,←Finset.sum_add_distrib,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : Integrable (fun ω => f i (ξ i ω)) μ := by
    obtain ⟨M,hm⟩ := (isCompact_closedBall (0:Vector p) δ).exists_bound_of_continuousOn
      (hf i).continuousOn
    refine (integrable_const M).mono' ((hf i).measurable.comp (h.measurable i)).aestronglyMeasurable ?_
    filter_upwards [h.bounded i] with ω hω
    exact hm _ (by simpa using hω)
  have hH := (quad_integral h H i).1
  have hK := (quad_integral h K i).1
  rw [← integral_div,← integral_add hi (hH.div_const 2),← integral_const_mul,←integral_const_mul]
  apply integral_mono_ae ((hi.add (hH.div_const 2)).const_mul σ) (hK.const_mul B)
  filter_upwards [h.bounded i] with ω hω
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hσ).trans
  exact he i _ hω

theorem row_continuous {U : Vector p → ℝ → ℝ} {W : Vector p → ℝ → Faces p}
    {C : ℝ} (hu : Continuous (fun r : Vector p × ℝ => U r.1 r.2))
    (hw : GoodRows W C) (q c a : ℝ) :
    Continuous (fun r : Vector p × ℝ × Vector p => rowDelta q c a U W r.1 r.2.1 r.2.2) := by
  have hz : Continuous (fun r : Vector p × ℝ × Vector p => r.1+r.2.2) :=
    continuous_fst.add (continuous_snd.comp continuous_snd)
  have hv : Continuous (fun r : Vector p × ℝ × Vector p => r.2.1) :=
    continuous_fst.comp continuous_snd
  have hs := slope_continuous hw
  exact (continuous_const.mul (((hu.comp (hz.prodMk hv)).sub
    (hu.comp (continuous_fst.prodMk hv))).sub (continuous_const.mul hs))).add
    (continuous_const.mul ((hs.comp (hz.prodMk continuous_snd)).sub hs))

theorem mask_distance (s : FaceSmoother p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (z : Vector p) (v : ℝ) {u w : Vector p} (hu : ‖u‖ ≤ δ) (hw : ‖w‖ ≤ δ)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) (thinningScale t)) :
    ‖scoreLine (maskInput s t z v) (signs u) r - maskInput s t (z+w) v‖ ≤ 4*δ := by
  rw [maskInput_add,scoreLine,scoreLine,add_sub_add_left_eq_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr.1,
    abs_of_nonneg (hr.1.trans hr.2)]
  have hu' := (signs_norm u).trans hu
  have hw' := (signs_norm w).trans hw
  have hd := (norm_nonneg _).trans hu
  have hg : thinningScale t ≤ 2 := by unfold thinningScale; linarith [ht.2]
  linarith only [mul_le_mul (hr.2.trans hg) hu' (norm_nonneg _) (by norm_num),
    mul_le_mul hg hw' (norm_nonneg _) (by norm_num)]

def RowStable (H K : Faces p → Matrix (Face p) (Face p) ℝ) (δ B : ℝ) : Prop :=
  ∀ x y v, ‖y-x‖ ≤ 4*δ → |quad (H y) v - quad (H x) v| ≤ B * quad (K x) v

def rowChange (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) (u : Vector p) :=
  rowDelta (thinningProbability t) ((t-3)/(1+t)^3) (thinningScale t)
    (onMask s A hb ht hd t) (maskRows s A hb ht hd t) z v u

theorem change_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    Continuous (fun r : Vector p × ℝ × Vector p => rowChange s A hb ht hd t r.1 r.2.1 r.2.2) :=
  row_continuous (U:=onMask s A hb ht hd t)
    (freeze_time (fun r (q : Vector p × ℝ) => onMask s A hb ht hd r q.1 q.2)
      (onMask_continuous s A hb ht hd) t) (maskRows_good s A hb ht hd t) _ _ _
end SharpV9
