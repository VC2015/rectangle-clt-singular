import SharpV9.TubeWindow

/-! At each score vector we shift the thresholds instead of shifting
the Gaussian base point. This allows arbitrary laws of the displaced scores. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open RectangleCLT.Companion.SignedSurface
variable {p m n r : ℕ}

def edgeCenter (U : Face p → Vector r) (f : Fin m ≃ Face p) (h σ : ℝ)
    (z : (ℝ × (Face m → ℝ)) × Vector r) : Faces p :=
  fun i => h * Real.log (z.1.2 (f.symm i,true) / z.1.1) - σ*faceDot (U i) z.2

theorem center_measurable (U : Face p → Vector r) (f : Fin m ≃ Face p) (h σ : ℝ) :
    Measurable (edgeCenter U f h σ) := by
  apply measurable_pi_lambda
  intro i
  unfold edgeCenter faceDot
  fun_prop

def edgeLevels (U : Face p → Vector r) (f : Fin m ≃ Face p) (h σ : ℝ) (y : Faces p)
    (e : ℝ × (Face m → ℝ)) : Vector m :=
  fun j => (gammaAdjustedThreshold (fun i => -y (f i)) h e j-faceDot (U (f j)) 0)/σ

theorem edge_in_window (U : Face p → Vector r) (f : Fin m ≃ Face p)
    {h σ : ℝ} (hs : 0 < σ) (y : Faces p) (e : ℝ × (Face m → ℝ)) (g : Vector r)
    (hg : g ∈ fourthOuterLayer (fun j => U (f j)) (edgeLevels U f h σ y e)
      (fourthThreeFaceRadius U)) :
    y ∈ window (edgeCenter U f h σ (e,g)) (σ / supplementalHRadius U g) := by
  have he (j : Fin m) : σ*(faceDot (U (f j)) g-edgeLevels U f h σ y e j) =
      y (f j)-edgeCenter U f h σ (e,g) (f j) := by
    simp only [edgeLevels,gammaAdjustedThreshold,edgeCenter,f.symm_apply_apply,
      show faceDot (U (f j)) 0 = 0 by simp [faceDot]]
    field_simp
    ring
  change (∀ j, faceDot (U (f j)) g ≤ edgeLevels U f h σ y e j +
    1/supplementalHRadius U g) ∧ ¬ ∀ j, faceDot (U (f j)) g ≤ edgeLevels U f h σ y e j at hg
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [←he,show σ/supplementalHRadius U g = σ*(1/supplementalHRadius U g) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hg.1 j]) hs.le
  · obtain ⟨j,hj⟩ := not_forall.mp hg.2
    refine ⟨f j,?_⟩
    rw [←he]
    exact mul_nonneg hs.le (sub_nonneg.mpr (not_le.mp hj).le)

def edgeLaw (m r : ℕ) := (gammaRectangleLaw m 0).prod (standardGaussian r)

theorem edge_sq (hp : 1 ≤ p) (U : Face p → Vector r) (m : ℕ) :
    Integrable (fun z => supplementalHRadius U z.2 ^ 2) (edgeLaw m r) := by
  simpa only [one_mul] using (integrable_const (μ:=gammaRectangleLaw m 0) (1:ℝ)).mul_prod
    (supplementalHRadius_moment_le hp U 2).1

theorem edge_inner (hp : 1 ≤ p) (U : Face p → Vector (n+1)) (f : Fin m ≃ Face p)
    {h σ : ℝ} (hs : 0 < σ) (hu : ∀ i, vectorNormSq (U i) = 1)
    (y : Faces p) (e : ℝ × (Face m → ℝ))
    (he : ∀ j, ResidualThresholdRegularity (fun i => U (f i)) (edgeLevels U f h σ y e) j) :
    (∑ q : Fin m × Fin m, positiveEdgeTubeCoefficient (fun i => U (f i))
      (edgeLevels U f h σ y e) 0 q) ≤
      (1024*Real.pi*Real.exp ((3:ℝ)/2))*(∫ g,
        tubeTest σ (edgeCenter U f h σ (e,g)) (supplementalHRadius U g) y ∂standardGaussian (n+1)) := by
  apply (positiveEdgeTubeCoefficient_second_threeFace_bound hp U f
    (edgeLevels U f h σ y e) (fun j => hu (f j)) he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := tube_integrable (standardGaussian (n+1)) σ
    ((center_measurable U f h σ).comp (measurable_const (a:=e) |>.prodMk measurable_id))
    (measurable_supplementalHRadius U) (measurable_const (a:=y)) (supplementalHRadius_moment_le hp U 2).1
  refine integral_mono_of_nonneg ?_ hi ?_
  · filter_upwards with g
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) g
  filter_upwards with g
  change _ ≤ tubeTest σ (edgeCenter U f h σ (e,g)) (supplementalHRadius U g) y
  unfold tubeTest
  by_cases hg : g ∈ fourthOuterLayer (fun i => U (f i)) (edgeLevels U f h σ y e) (fourthThreeFaceRadius U)
  · rw [indicator_of_mem hg, indicator_of_mem (edge_in_window U f hs y e g hg)]
  · rw [indicator_of_not_mem hg]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
end SharpV9
