import SharpV9.Estimates

/-! The regularization loss is a sum of nonnegative terms. We retain
the physical Gaussian direction in the inner sum. -/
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

theorem trace_diag_expand (R : Matrix (Face p) (Fin p) ℝ)
    (H : Matrix (Face p) (Face p) ℝ) (hH : H.IsSymm) (d : Faces p)
    (hd : ∀ i, 0 < d i) :
    (R*R.transpose*(H*(diagonal d)⁻¹*H)).trace =
      ∑ i, ∑ j, ((H*R) i j)^2 / d i := by
  rw [trace_factor _ _ _ hH, diag_formula _ hd, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply,div_eq_mul_inv]
  ring

def lossTerm (w τ a : ℝ) := τ*a^2/(w*(w+τ))

theorem lossTerm_nonneg {w τ : ℝ} (hw : 0 < w) (ht : 0 < τ) (a : ℝ) :
    0 ≤ lossTerm w τ a := by unfold lossTerm; positivity

theorem trace_loss (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (t : ℝ) (y : Faces p) :
    (factor A*(factor A).transpose * fullMatrix ℓ (noise A t) y).trace -
      traceEnergy A ℓ τ t y =
    ∑ i, ∑ j, lossTerm (faceDensity ℓ (noise A t) y i) τ
      ((faceHessian ℓ (noise A t) y * factor A) i j) := by
  have hh := faceHessian_symm ℓ (noise A t) y
  unfold fullMatrix traceEnergy
  rw [trace_diag_expand _ _ hh _ (density_strict _ hl _),
      trace_diag_expand _ _ hh _ (diag_pos _ hl ht _),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hp := density_strict (noise A t) hl y i
  have hp' := add_pos hp ht
  unfold ridgeDiag lossTerm
  field_simp
  ring

def maskLoss (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) :=
  let y := solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v)
  ∑ i, ∑ j, lossTerm (faceDensity s.bandwidth (noise A t) y i) τ
    ((faceHessian s.bandwidth (noise A t) y * factor A) i j)

theorem regError_eq (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    regError μ ξ s A hb ht hd t = selectorValue μ ξ (maskLoss s A hb ht hd) t := by
  unfold regError selectorValue
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [←mul_sub]
  congr 1
  have hp := mask_integrable h m (g:=maskCost s A (fullAt s A hb ht hd t))
    (maskCost_continuous s A _ (fullAt_continuous s A hb ht hd t)) t
  have hi := mask_integrable h m (g:=maskEnergy s A hb ht hd) (maskEnergy_continuous s A hb ht hd) t
  unfold maskMean
  rw [←integral_sub hp hi]
  apply integral_congr_ae
  filter_upwards with r
  exact trace_loss A s.bandwidth_pos ht t
    (solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t (maskObservationSum ξ m r.1) r.2))

theorem regError_nonneg (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) 1) :
    0 ≤ regError μ ξ s A hb ht hd t := by
  rw [regError_eq h]
  apply Finset.sum_nonneg
  intro m _
  apply mul_nonneg (Kane.maskWeight_nonneg (thinningProbability_nonneg hm.2)
    (thinningProbability_le_one hm.1) m)
  apply integral_nonneg
  intro r
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    lossTerm_nonneg (density_strict _ s.bandwidth_pos _ _) ht _))

end SharpV9
