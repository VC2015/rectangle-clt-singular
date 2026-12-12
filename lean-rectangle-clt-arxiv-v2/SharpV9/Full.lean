import SharpV9.Second

/-! Positivity of each integrated logistic weight permits us to work
with the unregularized matrix even if the signed covariance is singular. -/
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

theorem density_strict (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (i : Face p) :
    0 < faceDensity ℓ ν x i := by
  apply (integral_pos_iff_support_of_nonneg (fun z => (weight_bounds hl (x+z) i).1.le)
    (weight_integrable ν hl x i)).mpr
  have hs : Function.support (fun z => weight ℓ (x+z) i) = Set.univ := by
    ext z
    exact iff_of_true (weight_bounds hl (x+z) i).1.ne' (Set.mem_univ z)
  rw [hs,measure_univ]
  exact zero_lt_one

def fullMatrix (ℓ : ℝ) (ν : Measure (Faces p)) (y : Faces p) :=
  let H := faceHessian ℓ ν y
  H * (diagonal (faceDensity ℓ ν y))⁻¹ * H

theorem full_continuous (A : Matrix (Fin p) (Fin p) ℝ) {ℓ : ℝ} (hl : 0 < ℓ)
    (i j : Face p) :
    Continuous (fun r : ℝ × Faces p => fullMatrix ℓ (noise A r.1) r.2 i j) := by
  have he (i j : Face p) : Continuous (fun r : ℝ × Faces p =>
      faceHessian ℓ (noise A r.1) r.2 i j) :=
    noise_continuous A (weightAction_continuous ℓ (Pi.single j 1) i)
      (fun x => weightAction_norm hl x (Pi.single j 1) i)
  have hi (i : Face p) : Continuous (fun r : ℝ × Faces p =>
      (faceDensity ℓ (noise A r.1) r.2 i)⁻¹) :=
    (joint_density A hl i).inv₀ (fun r => (density_strict _ hl r.2 i).ne')
  simp only [fullMatrix,diag_formula _ (density_strict _ hl _),Matrix.mul_apply,
    Matrix.diagonal_apply]
  apply continuous_finset_sum
  intro k _
  apply Continuous.mul _ (he k j)
  apply continuous_finset_sum
  intro m _
  apply (he i m).mul
  by_cases h : m = k
  · simp only [if_pos h]
    exact hi _
  · simp only [if_neg h]
    exact continuous_const

def fullAt (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) (x : Faces p) :=
  fullMatrix s.bandwidth (noise A t) (solvedAt A s.bandwidth_pos hb ht hd t x)

theorem fullAt_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (i j : Face p) :
    Continuous (fun x => fullAt s A hb ht hd t x i j) := by
  have hc : Continuous (fun r : ℝ × Faces p => fullAt s A hb ht hd r.1 r.2 i j) :=
    compose_time (f:=fun u y => fullMatrix s.bandwidth (noise A u) y i j)
      (full_continuous A s.bandwidth_pos i j) (joint_solution A s.bandwidth_pos hb ht hd)
  exact freeze_time (fun t x => fullAt s A hb ht hd t x i j) hc t

def regError (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :=
  selectorValue μ ξ (maskCost s A (fullAt s A hb ht hd t)) t -
    selectorValue μ ξ (maskEnergy s A hb ht hd) t

def residual (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :=
  4*regError μ ξ s A hb ht hd t + 4*|meanDrift μ ξ s t (driftField s A hb ht hd t)|

theorem averaged_second (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) (1/2)) (K : Faces p → Matrix (Face p) (Face p) ℝ)
    (hK : ∀ i j, Continuous (fun x => K x i j))
    (hs : DriftUpper (driftField s A hb ht hd t) (fullAt s A hb ht hd t) K δ) :
    selectorValue μ ξ (maskCost s A K) t ≤
      4*selectorValue μ ξ (maskEnergy s A hb ht hd) t + residual μ ξ s A hb ht hd t := by
  apply (drift_estimate h s A hA hm hs (drift_good s A hb ht hd t)
    (fullAt_continuous s A hb ht hd t) hK).trans
  unfold residual regError
  exact le_of_eq (by ring)

end SharpV9
