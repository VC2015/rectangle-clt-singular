import SharpV9.EdgeCenter

/-! The v1 mixed coarea identity is pointwise in the offsets. We use it at
zero with offsets equal to the negatives of the actual displaced scores. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open RectangleCLT.Companion.SignedSurface
variable {p m n r : ℕ}

def edgeMean (U : Face p → Vector r) (f : Fin m ≃ Face p) (h σ : ℝ) (y : Faces p) :=
  ∫ z, tubeTest σ (edgeCenter U f h σ z) (supplementalHRadius U z.2) y ∂edgeLaw m r

def tubeConstant := 1024*Real.pi*Real.exp ((3:ℝ)/2)

theorem gamma_edge_bound (hp : 1 ≤ p) (U : Face p → Vector (n+1)) (f : Fin m ≃ Face p)
    {h σ : ℝ} (hh : 0 < h) (hs : 0 < σ) (hu : ∀ i, vectorNormSq (U i) = 1)
    (y : Faces p) :
    positiveGammaSoftOrderedPairMass (fun j => U (f j)) (fun i => -y (f i)) h σ 0 ≤
      h^2/(2*σ^2) * (tubeConstant * edgeMean U f h σ y) := by
  let a := fun i => -y (f i)
  let u := fun j => U (f j)
  have hac := supplementalH_gammaThreshold_absolutelyContinuous a hh 0
  have hreg := ae_of_ae_map (measurable_gammaAdjustedThreshold a h).aemeasurable
    (hac.ae_le (ae_affine_residualThresholdRegularity u 0 hs.ne'))
  have hi := tube_integrable ((gammaRectangleLaw m 0).prod (standardGaussian (n+1))) σ
    (center_measurable U f h σ) ((measurable_supplementalHRadius U).comp measurable_snd)
    (measurable_const (a:=y)) (edge_sq hp U m)
  dsimp only [Function.comp_apply] at hi
  rw [positiveGammaSoftOrderedPairMass_eq_gamma _ (fun i => hu (f i)) _ hh hs,
    edgeMean,edgeLaw,integral_prod _ hi,←integral_const_mul tubeConstant]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono_of_nonneg ?_ (hi.integral_prod_left.const_mul tubeConstant) ?_
  · filter_upwards with e
    exact Finset.sum_nonneg fun q _ => positiveEdgeTubeCoefficient_nonneg _ _ _ q
  filter_upwards [hreg] with e he
  exact edge_inner hp U f hs hu y e he

theorem edge_mean_bound (hp : 1 ≤ p) (U : Face p → Vector r) (f : Fin m ≃ Face p)
    (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ] {K σ : ℝ} (h : ℝ)
    (hw : WindowBound ρ K) (hK : 0 ≤ K) (hs : 0 < σ) :
    Integrable (edgeMean U f h σ) ρ ∧
    (∫ y, edgeMean U f h σ y ∂ρ) ≤ K*σ*(Real.sqrt (dimensionLog p)*Real.exp 26) := by
  letI : IsProbabilityMeasure (edgeLaw m r) := by unfold edgeLaw; infer_instance
  have he := supplementalHRadius_moment_le hp U 1
  simp only [pow_one] at he
  have hj : Integrable (fun z => supplementalHRadius U z.2) (edgeLaw m r) := by
    simpa only [one_mul] using (integrable_const (μ:=gammaRectangleLaw m 0) (1:ℝ)).mul_prod he.1
  have hb := window_average (edgeLaw m r) ρ hw hs (center_measurable U f h σ)
    ((measurable_supplementalHRadius U).comp measurable_snd) (fun z => supplementalHRadius_pos U z.2)
    (edge_sq hp U m) hj
  refine ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  change (∫ z, supplementalHRadius U z.2 ∂edgeLaw m r) ≤ _
  rw [edgeLaw,integral_fun_snd (supplementalHRadius U),measureReal_univ_eq_one,one_smul]
  norm_num at he
  exact he.2
end SharpV9
