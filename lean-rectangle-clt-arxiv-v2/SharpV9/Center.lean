import SharpV9.Regroup

/-! The actual masked derivative is the heat term plus a sum of
centered one-row changes. We use the v1 mass and amplitude identities. -/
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


def maskRemainder (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (i : Fin n) (m : Kane.Cube n) :=
  centeredRow (thinningProbability t) ((t-3)/(1+t)^3) (thinningScale t)
    (fun m => maskMean μ ξ m (onMask s A hb ht hd) t)
    (rowMean μ ξ (maskRows s A hb ht hd t)) i m

theorem centered_deriv (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (htm : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (valuePath s μ ξ A hb ht hd)
      (selectorValue μ ξ (maskTrace s A hb ht hd) t +
        ∑ i, ∑ m, Kane.maskWeight (thinningProbability t) m *
          maskRemainder μ ξ s A hb ht hd t i m) t := by
  have hh := valuePath_deriv h s A hb ht hd htm
  have he := regroup (thinningProbability t) ((t-3)/(1+t)^3) (thinningScale t)
    (fun m => maskMean μ ξ m (onMask s A hb ht hd) t)
    (fun m => maskMean μ ξ m (maskTrace s A hb ht hd) t)
    (rowMean μ ξ (maskRows s A hb ht hd t))
    (disabled_zero h (maskRows_good s A hb ht hd t))
  unfold selectorRate at hh
  simp_rw [mask_split h s A hb ht hd t] at hh
  rw [he] at hh
  exact hh

def rowDelta (q c a : ℝ) (U : Vector p → ℝ → ℝ) (W : Vector p → ℝ → Faces p)
    (z : Vector p) (v : ℝ) (u : Vector p) :=
  c*(U (z+u) v - U z v - a*rowSlope W z v u) +
    q*(rowSlope W (z+u) v u - rowSlope W z v u)

theorem rowDelta_mean (h : BoundedIndependentHypotheses μ ξ δ)
    {U : ℝ → Vector p → ℝ → ℝ}
    (hu : Continuous (fun r : ℝ × Vector p × ℝ => U r.1 r.2.1 r.2.2))
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C)
    (t q c a : ℝ) (i : Fin n) (m : Kane.Cube n) :
    centeredRow q c a (fun m => maskMean μ ξ m U t) (rowMean μ ξ W) i m =
      ∫ r, rowDelta q c a (U t) W (maskObservationSum ξ (Function.update m i false) r.1)
        r.2 (ξ i r.1) ∂μ.prod unitShift := by
  let z := fun (b : Bool) (r : Ω × ℝ) => maskObservationSum ξ (Function.update m i b) r.1
  let V := fun b (r : Ω × ℝ) => U t (z b r) r.2
  let G := fun b (r : Ω × ℝ) => rowSlope W (z b r) r.2 (ξ i r.1)
  have hv (b) : Integrable (V b) (μ.prod unitShift) := mask_integrable h _ hu t
  have hg (b) : Integrable (G b) (μ.prod unitShift) := slope_integrable h hw i _
  have e (r : Ω × ℝ) : z true r = z false r + ξ i r.1 := by
    simp only [z,maskObservationSum_update_add ξ m i true,ite_true]
  have he (r : Ω × ℝ) : rowDelta q c a (U t) W (z false r) r.2 (ξ i r.1) =
      c*(V true r - V false r - a*G false r) + q*(G true r - G false r) := by
    unfold rowDelta
    rw [←e]
  change _ = ∫ r, rowDelta q c a (U t) W (z false r) r.2 (ξ i r.1) ∂μ.prod unitShift
  simp_rw [he]
  have h1 : Integrable (fun r => V true r - V false r) (μ.prod unitShift) :=
    (hv true).sub (hv false)
  have h2 : Integrable (fun r => c*(V true r - V false r - a*G false r)) (μ.prod unitShift) :=
    (h1.sub ((hg false).const_mul a)).const_mul c
  have h3 : Integrable (fun r => q*(G true r - G false r)) (μ.prod unitShift) :=
    ((hg true).sub (hg false)).const_mul q
  rw [integral_add h2 h3,integral_const_mul, integral_const_mul,
    integral_sub h1 ((hg false).const_mul a),
    integral_sub (hv true) (hv false),integral_sub (hg true) (hg false),integral_const_mul]
  rfl

theorem rowDelta_copy (h : BoundedIndependentHypotheses μ ξ δ)
    {U : ℝ → Vector p → ℝ → ℝ}
    (hu : Continuous (fun r : ℝ × Vector p × ℝ => U r.1 r.2.1 r.2.2))
    {W : Vector p → ℝ → Faces p} {C : ℝ} (hw : GoodRows W C)
    (t q c a : ℝ) (i : Fin n) (m : Kane.Cube n)
    {M : ℝ} (hb : ∀ z v, ‖U t z v‖ ≤ M) :
    centeredRow q c a (fun m => maskMean μ ξ m U t) (rowMean μ ξ W) i m =
      ∫ v, ∫ ω, ∫ ω', rowDelta q c a (U t) W
        (maskObservationSum ξ (Function.update m i false) ω) v (ξ i ω') ∂μ ∂μ ∂unitShift := by
  let Z := maskObservationSum ξ (Function.update m i false)
  have hz := measurable_maskObservationSum ξ h.measurable (Function.update m i false)
  have hc := freeze_time (fun t (r : Vector p × ℝ) => U t r.1 r.2) hu t
  let F (v : ℝ) (r : Vector p × Vector p) := rowDelta q c a (U t) W r.2 v r.1
  have hF : Continuous (fun r : ℝ × Vector p × Vector p => F r.1 r.2) := by
    have hs := slope_continuous hw
    change Continuous (fun r : ℝ × Vector p × Vector p =>
      c*((U t (r.2.2+r.2.1) r.1 - U t r.2.2 r.1) - a*rowSlope W r.2.2 r.1 r.2.1) +
        q*(rowSlope W (r.2.2+r.2.1) r.1 r.2.1 - rowSlope W r.2.2 r.1 r.2.1))
    have h1 := continuous_fst.comp (continuous_snd (X:=ℝ) (Y:=Vector p × Vector p))
    have h2 := continuous_snd.comp (continuous_snd (X:=ℝ) (Y:=Vector p × Vector p))
    exact (continuous_const.mul (((hc.comp ((h2.add h1).prodMk continuous_fst)).sub
      (hc.comp (h2.prodMk continuous_fst))).sub (continuous_const.mul
      (hs.comp (h2.prodMk (continuous_fst.prodMk h1)))))).add
      (continuous_const.mul ((hs.comp ((h2.add h1).prodMk (continuous_fst.prodMk h1))).sub
      (hs.comp (h2.prodMk (continuous_fst.prodMk h1)))))
  let B := |c| * (M+M+|a| * (C*δ)) + |q| * (C*δ + C*δ)
  have hB (v : ℝ) (u z : Vector p) (hu' : ‖u‖ ≤ δ) : ‖F v (u,z)‖ ≤ B := by
    have hg (z) := (hw.2.2 z v u).trans (mul_le_mul_of_nonneg_left hu' hw.2.1)
    unfold F rowDelta B
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _)))
        (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)))) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hg _) (hg _))) (abs_nonneg _))
  have hi : Integrable (fun r : Ω × ℝ => F r.2 (ξ i r.1,Z r.1)) (μ.prod unitShift) := by
    refine (integrable_const B).mono' (hF.measurable.comp (measurable_snd.prodMk
      (((h.measurable i).comp measurable_fst).prodMk (hz.comp measurable_fst)))).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=unitShift)).ae (h.bounded i)] with r hr
    exact hB _ _ _ hr
  rw [rowDelta_mean h hu hw t q c a i m]
  change (∫ r : Ω × ℝ, F r.2 (ξ i r.1,Z r.1) ∂μ.prod unitShift) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with v
  have hm := (freeze_time F hF v).measurable
  exact integral_indep_pair_eq_double μ _ _ (h.measurable i) hz
    (indepFun_maskObservationSum_leaveOne μ ξ h.measurable h.independent m i)
    (F v) hm (integrable_pair_of_bounded_first μ _ _ (h.measurable i) hz (h.bounded i) _ hm (hB v))

end SharpV9
