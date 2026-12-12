import SharpV9.Full
import SharpV9.Time

/-! The two local inequalities suffice at every interior time.
There is no need to choose a measurable family of comparison matrices.
Only the integrated residual involves integration in time. -/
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

def LocalBounds (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t δ B : ℝ) : Prop :=
  ∃ K : Faces p → Matrix (Face p) (Face p) ℝ,
    (∀ i j, Continuous (fun x => K x i j)) ∧
    (∀ x v, 0 ≤ quad (K x) v) ∧ 144*δ ≤ B ∧
    RowStable (pathHessian A s.bandwidth_pos hb ht hd t) K δ (144*δ) ∧
    DriftUpper (driftField s A hb ht hd t) (fullAt s A hb ht hd t) K δ

/-- Keep the actual expected trace and the coefficient of δ visible until
the two estimates have been combined. No measurable selection in t is needed. -/
theorem coupled_bounds (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l σ B t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hσ : |σ| ≤ 1) (hsg : σ*l = |l|) (hm : t ∈ Ioc (0:ℝ) (1/2))
    (hs : LocalBounds s A hb ht hd t δ B) :
    let i := selectorValue μ ξ (maskEnergy s A hb ht hd) t
    ∃ K : Faces p → Matrix (Face p) (Face p) ℝ,
      let k := selectorValue μ ξ (maskCost s A K) t
      0 ≤ k ∧ 144*δ ≤ B ∧
      σ*deriv (valuePath s μ ξ A hb ht hd) t ≤ -|l|/4*i + 576*δ*k ∧
      k ≤ 4*i + residual μ ξ s A hb ht hd t := by
  intro i
  obtain ⟨K,hK,hpos,hδ,hF,hG⟩ := hs
  refine ⟨K,?_,hδ,?_,averaged_second h s A hA hb ht hd ⟨hm.1.le,hm.2⟩ K hK hG⟩
  · apply Finset.sum_nonneg
    intro m _
    apply mul_nonneg (Kane.maskWeight_nonneg
      (thinningProbability_nonneg (by linarith [hm.2])) (thinningProbability_le_one hm.1.le) m)
    apply integral_nonneg
    intro z
    simp only [maskCost,Pi.zero_apply]
    rw [←common_trace h A hA]
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => hpos _ _
  · apply (averaged_first h s A hA hb ht hd hm hσ hsg K hF hK).trans_eq
    rw [show (4:ℝ)*(144*δ) = 576*δ by ring]

theorem flow_actual (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l σ B b c E : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hσ : |σ| ≤ 1) (hsg : σ*l = |l|) (hb0 : 0 ≤ b) (hc : c ≤ 1/2)
    (hB : 0 ≤ B) (hsmall : 64*B ≤ |l|)
    (hs : ∀ t ∈ Ioo b c, LocalBounds s A hb ht hd t δ B)
    (hi : IntegrableOn (fun t => 4*B*residual μ ξ s A hb ht hd t) (Icc b c) volume)
    (he : (∫ t in b..c, 4*B*residual μ ξ s A hb ht hd t) ≤ E) :
    Flow (fun t => σ * valuePath s μ ξ A hb ht hd t) b c E := by
  let i := selectorValue μ ξ (maskEnergy s A hb ht hd)
  let R := residual μ ξ s A hb ht hd
  let Q := valuePath s μ ξ A hb ht hd
  refine ⟨fun t => σ*deriv Q t,i,fun t => 4*i t+R t,R,4*B,|l|/4,4,
    by positivity,by linarith only [hsmall],?_,?_,hi,he⟩
  · apply continuousOn_const.mul
    apply (valuePath_continuous μ h.measurable s A hb ht hd).mono
    intro t hu
    exact ⟨hb0.trans hu.1,hu.2.trans (by linarith)⟩
  · intro t hu
    have hm : t ∈ Ioc (0:ℝ) (1/2) := ⟨hb0.trans_lt hu.1,hu.2.le.trans hc⟩
    have hm' : t ∈ Ioo (0:ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
    obtain ⟨K,hK,hδ,hF,hG⟩ := coupled_bounds h s A hA hb ht hd hσ hsg hm (hs t hu)
    have hq : HasDerivAt Q (deriv Q t) t :=
      (centered_deriv h s A hb ht hd hm').differentiableAt.hasDerivAt
    refine ⟨hq.const_mul σ,averaged_energy_nonneg μ ξ s A hb ht hd
      (Ioo_subset_Icc_self hm'),?_,le_rfl⟩
    rw [← neg_div]
    apply hF.trans
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by linarith only [hδ] :
      576*δ ≤ 4*B) hK).trans (mul_le_mul_of_nonneg_left hG (by positivity)))

end SharpV9
