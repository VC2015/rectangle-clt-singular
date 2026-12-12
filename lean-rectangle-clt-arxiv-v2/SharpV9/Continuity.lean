import SharpV9.Selector

/-! The perturbed test is uniformly bounded by 1+|λ|/ℓ. No bounded
support assumption is needed for this continuity argument. -/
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


theorem test_norm (ν : Measure (Faces p)) [IsProbabilityMeasure ν] (ℓ : ℝ) (y : Faces p) :
    ‖test ℓ ν y‖ ≤ 1 := by
  rw [test,norm_neg]
  apply (norm_integral_le_integral_norm _).trans
  have hi := logistic_integrable ν ℓ (g:=fun z => y+z) (measurable_const.add measurable_id)
  have hh (z : Faces p) : ‖logistic ℓ (y+z)‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (logistic_bounds ℓ _).1]
    exact (logistic_bounds ℓ _).2
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono hi.norm (integrable_const (1:ℝ)) hh

theorem total_bound (ν : Measure (Faces p)) [IsProbabilityMeasure ν] {ℓ : ℝ}
    (hl : 0 < ℓ) (y : Faces p) : totalDensity ℓ ν y ≤ 1/ℓ := by
  rw [totalDensity_eq ν hl]
  have hi : Integrable (fun z => rateSum ℓ (y+z)) ν := by
    simpa only [add_comm y] using rate_integrable ν hl y
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono hi (integrable_const (1/ℓ)) (fun _ => (rate_bounds hl _).2)

def pathKernel (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x : Faces p) :=
  pertTest ℓ β τ l (noise A t) x (solve (perturb_lipschitz (noise A t) hl hb ht hd) x)

theorem pathKernel_eq (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x : Faces p) :
    let y := solve (perturb_lipschitz (noise A t) hl hb ht hd) x
    pathKernel A hl hb ht hd t x =
      test ℓ (noise A t) y + correction ℓ τ l (noise A t) y :=
  pertTest_eq (noise A t) hl hb ht (l:=l) (solve_eq (perturb_lipschitz (noise A t) hl hb ht hd) x)

theorem pathKernel_norm (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x : Faces p) : ‖pathKernel A hl hb ht hd t x‖ ≤ 1+|l| * (1/ℓ) := by
  simp only [pathKernel_eq]
  apply (norm_add_le _ _).trans
  apply add_le_add (test_norm _ _ _)
  rw [Real.norm_eq_abs]
  exact (correction_bound _ hl ht _ _).trans (mul_le_mul_of_nonneg_left
    (total_bound _ hl _) (abs_nonneg _))

theorem eval_continuous {G H : ℝ → Faces p → ℝ} {Y : ℝ × Faces p → Faces p}
    (hg : Continuous (fun r : ℝ × Faces p => G r.1 r.2))
    (hh : Continuous (fun r : ℝ × Faces p => H r.1 r.2)) (hy : Continuous Y) :
    Continuous (fun r => G r.1 (Y r) + H r.1 (Y r)) :=
  (hg.comp (continuous_fst.prodMk hy)).add (hh.comp (continuous_fst.prodMk hy))

theorem pathKernel_continuous (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9) :
    Continuous (fun r : ℝ × Faces p => pathKernel A hl hb ht hd r.1 r.2) := by
  simp only [pathKernel_eq]
  exact eval_continuous (G:=fun t => test ℓ (noise A t))
    (H:=fun t => correction ℓ τ l (noise A t)) (joint_test A ℓ)
    (joint_correction A hl ht l) (joint_solution A hl hb ht hd)

theorem valuePath_continuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    ContinuousOn (valuePath s μ ξ A hb ht hd) (Icc (0:ℝ) 1) :=
  input_integral_continuous μ hξ s (G:=pathKernel A s.bandwidth_pos hb ht hd)
    (pathKernel_continuous A s.bandwidth_pos hb ht hd)
    (pathKernel_norm A s.bandwidth_pos hb ht hd)

theorem input_selector (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p)
    {G : ℝ → Faces p → ℝ} (hc : Continuous (fun r : ℝ × Faces p => G r.1 r.2))
    {M : ℝ} (hbd : ∀ t y, ‖G t y‖ ≤ M) {t : ℝ} (htm : t ∈ Icc (0:ℝ) 1) :
    (∫ x, G t x ∂inputLaw s μ ξ t) =
      ∑ mask, Kane.maskWeight (thinningProbability t) mask *
        ∫ ω, shiftAverage s G t (thinningScale t • maskObservationSum ξ mask ω) ∂μ := by
  rw [input_integral μ hξ s (G:=G) hc hbd htm]
  have hm : Measurable (shiftAverage s G t) :=
    (shiftAverage_continuous s (G:=G) hc hbd).measurable.comp (measurable_const.prodMk measurable_id)
  apply raw_selector hξ htm hm (M:=M)
  intro x
  unfold shiftAverage
  exact (norm_integral_le_of_norm_le_const (μ:=unitShift)
    (f:=fun v => G t (faceInput s x (shiftWidth s) v))
    (ae_of_all _ fun v => hbd t (faceInput s x (shiftWidth s) v))).trans (by simp)

theorem valuePath_selector (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hξ : ∀ i, Measurable (ξ i)) (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    {t : ℝ} (htm : t ∈ Icc (0:ℝ) 1) :
    valuePath s μ ξ A hb ht hd t =
      ∑ mask, Kane.maskWeight (thinningProbability t) mask *
        ∫ ω, shiftAverage s (pathKernel A s.bandwidth_pos hb ht hd) t
          (thinningScale t • maskObservationSum ξ mask ω) ∂μ := by
  exact input_selector μ hξ s (G:=pathKernel A s.bandwidth_pos hb ht hd)
    (pathKernel_continuous A s.bandwidth_pos hb ht hd)
    (pathKernel_norm A s.bandwidth_pos hb ht hd) htm

end SharpV9
