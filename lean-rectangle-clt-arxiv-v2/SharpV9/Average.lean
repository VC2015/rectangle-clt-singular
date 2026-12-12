import SharpV9.Point
import SharpV9.Energy

/-! We average the signed inequality under the observation law and the
uniform shift. All the matrices in the error are evaluated at the full score. -/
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

omit [IsProbabilityMeasure μ] in
theorem integrate_damping {F : Fin n → Ω → ℝ} {d e k : Ω → ℝ} {σ a b : ℝ}
    (hd : Integrable d μ) (hF : ∀ i, Integrable (F i) μ)
    (he : Integrable e μ) (hk : Integrable k μ)
    (hp : ∀ᵐ r ∂μ, σ*(d r + ∑ i, F i r) ≤ a*e r + b*k r) :
    σ*((∫ r, d r ∂μ) + ∑ i, ∫ r, F i r ∂μ) ≤ a*(∫ r, e r ∂μ) + b*(∫ r, k r ∂μ) := by
  have hi : Integrable (fun r => ∑ i, F i r) μ :=
    integrable_finset_sum _ (fun i _ => hF i)
  rw [←integral_finset_sum _ (fun i _ => hF i),←integral_add hd hi,←integral_const_mul,
    ←integral_const_mul,←integral_const_mul,←integral_add (he.const_mul a) (hk.const_mul b)]
  exact integral_mono_ae ((hd.add hi).const_mul σ) ((he.const_mul a).add (hk.const_mul b)) hp

def maskCost (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (K : Faces p → Matrix (Face p) (Face p) ℝ) (t : ℝ) (z : Vector p) (v : ℝ) :=
  (factor A*(factor A).transpose * K (maskInput s t z v)).trace

theorem maskCost_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (K : Faces p → Matrix (Face p) (Face p) ℝ) (hc : ∀ i j, Continuous (fun x => K x i j)) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskCost s A K r.1 r.2.1 r.2.2) := by
  simp only [maskCost, Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul ((hc j i).comp (maskInput_continuous s))

theorem first_on_mask (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l t σ B : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Ioc (0:ℝ) (1/2)) (hσ : |σ| ≤ 1) (hsg : σ*l = |l|)
    (K : Faces p → Matrix (Face p) (Face p) ℝ)
    (hs : RowStable (pathHessian A s.bandwidth_pos hb ht hd t) K δ B)
    (hc : ∀ i j, Continuous (fun x => K x i j)) (m : Kane.Cube n) :
    σ*(maskMean μ ξ m (maskTrace s A hb ht hd) t +
        ∑ i, maskRemainder μ ξ s A hb ht hd t i m) ≤
      -|l|/4 * maskMean μ ξ m (maskEnergy s A hb ht hd) t +
        (4*B)*maskMean μ ξ m (maskCost s A K) t := by
  simp_rw [remainder_integral h s A hb ht hd t]
  have hi (i) := copied_integrable h m i (F:=rowChange s A hb ht hd t)
    (change_continuous s A hb ht hd t)
  refine integrate_damping
    (mask_integrable h m (g:=maskTrace s A hb ht hd) (maskTrace_continuous s A hb ht hd) t) hi
    (mask_integrable h m (g:=maskEnergy s A hb ht hd) (maskEnergy_continuous s A hb ht hd) t)
    (mask_integrable h m (g:=maskCost s A K) (maskCost_continuous s A K hc) t) ?_
  have ha : ∀ᵐ ω ∂μ, ∀ i, ‖ξ i ω‖ ≤ δ := ae_all_iff.mpr h.bounded
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=unitShift)).ae ha] with q hq
  exact pointwise_first h s A hA hb ht hd htm hσ hsg K hs m q.1 hq q.2

theorem finite_damping (w d e k : Kane.Cube n → ℝ) (F : Fin n → Kane.Cube n → ℝ)
    {σ a b : ℝ} (hw : ∀ m, 0 ≤ w m)
    (h : ∀ m, σ*(d m + ∑ i, F i m) ≤ a*e m + b*k m) :
    σ*((∑ m, w m*d m) + ∑ i, ∑ m, w m*F i m) ≤
      a*(∑ m, w m*e m) + b*(∑ m, w m*k m) := by
  rw [Finset.sum_comm (f:=fun i m => w m * F i m),←Finset.sum_add_distrib,
      Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [←Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (h m) (hw m)]

theorem averaged_first (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l t σ B : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Ioc (0:ℝ) (1/2)) (hσ : |σ| ≤ 1) (hsg : σ*l = |l|)
    (K : Faces p → Matrix (Face p) (Face p) ℝ)
    (hs : RowStable (pathHessian A s.bandwidth_pos hb ht hd t) K δ B)
    (hc : ∀ i j, Continuous (fun x => K x i j)) :
    σ*deriv (valuePath s μ ξ A hb ht hd) t ≤
      -|l|/4 * selectorValue μ ξ (maskEnergy s A hb ht hd) t +
        (4*B)*selectorValue μ ξ (maskCost s A K) t := by
  have h1 : t < 1 := by linarith [htm.2]
  rw [(centered_deriv h s A hb ht hd ⟨htm.1,h1⟩).deriv]
  exact finite_damping (Kane.maskWeight (thinningProbability t))
    (fun m => maskMean μ ξ m (maskTrace s A hb ht hd) t)
    (fun m => maskMean μ ξ m (maskEnergy s A hb ht hd) t)
    (fun m => maskMean μ ξ m (maskCost s A K) t)
    (maskRemainder μ ξ s A hb ht hd t)
    (Kane.maskWeight_nonneg (thinningProbability_nonneg h1.le) (thinningProbability_le_one htm.1.le))
    (first_on_mask h s A hA hb ht hd htm hσ hsg K hs hc)

end SharpV9
