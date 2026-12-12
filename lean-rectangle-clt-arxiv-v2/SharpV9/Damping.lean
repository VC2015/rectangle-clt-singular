import SharpV9.ResponseTime

/-! The time derivative and the spatial second derivative now come
from the very same perturbed kernel used at the endpoints. -/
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

def solvedAt (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x : Faces p) := solve (perturb_lipschitz (noise A t) hl hb ht hd) x

def pathGradient (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x : Faces p) := faceDensity ℓ (noise A t) (solvedAt A hl hb ht hd t x)

def pathHessian (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x : Faces p) :=
  let y := solvedAt A hl hb ht hd t x
  faceHessian ℓ (noise A t) y * response ℓ τ l (noise A t) y

def traceEnergy (A : Matrix (Fin p) (Fin p) ℝ) (ℓ τ t : ℝ) (y : Faces p) :=
  let H := faceHessian ℓ (noise A t) y
  let N := (diagonal (ridgeDiag ℓ τ (noise A t) y))⁻¹
  (factor A * (factor A).transpose * (H*N*H)).trace

theorem path_first (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x v : Faces p) :
    HasDerivAt (fun u => pathKernel A hl hb ht hd t (scoreLine x v u))
      (∑ i, pathGradient A hl hb ht hd t x i * v i) 0 :=
  solutionTest_deriv (noise A t) hl hb ht hd x v

theorem path_second (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (t : ℝ) (x v : Faces p) :
    HasDerivAt (fun u => pathGradient A hl hb ht hd t (scoreLine x v u))
      (pathHessian A hl hb ht hd t x *ᵥ v) 0 :=
  solutionGradient_deriv (noise A t) hl hb ht hd x v

theorem path_time (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l t : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (hp : 0 < t) (x : Faces p) :
    HasDerivAt (fun r => pathKernel A hl hb ht hd r x)
      (heatValue A ℓ t (solvedAt A hl hb ht hd t x)) t := by
  have h := pathKernel_deriv A hl hb ht hd hp (hasDerivAt_const t x)
  simpa only [gradValue,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using h

theorem path_damping (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ β τ l t σ : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ ℓ/9)
    (hp : 0 < t) (hs : σ*l = |l|) (x : Faces p) :
    σ * (deriv (fun r => pathKernel A hl hb ht hd r x) t -
      (factor A * (factor A).transpose * pathHessian A hl hb ht hd t x).trace/2) ≤
      -|l|/4 * traceEnergy A ℓ τ t (solvedAt A hl hb ht hd t x) := by
  rw [(path_time A hl hb ht hd hp x).deriv]
  exact face_damping (noise A t) hl ht hd hs (solvedAt A hl hb ht hd t x) (factor A)

theorem energy_nonneg (A : Matrix (Fin p) (Fin p) ℝ)
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (t : ℝ) (y : Faces p) :
    0 ≤ traceEnergy A ℓ τ t y := by
  have h0 : |(0:ℝ)| ≤ ℓ/9 := by rw [abs_zero]; positivity
  have hm := system_unit (noise A t) hl ht h0 y
  have hn : IsUnit (diagonal (ridgeDiag ℓ τ (noise A t) y)).det := by
    simpa only [systemMatrix,zero_smul,sub_zero] using hm
  exact (trace_damping (factor A) (ridgeDiag ℓ τ (noise A t) y)
    (faceHessian ℓ (noise A t) y) (systemMatrix ℓ τ 0 (noise A t) y)⁻¹
    (diagonal (ridgeDiag ℓ τ (noise A t) y))⁻¹ 0 (faceHessian_symm _ _ _)
    (scaled_row _ hl ht h0 _) (Matrix.mul_nonsing_inv _ hm) (Matrix.mul_nonsing_inv _ hn)).1
end SharpV9
