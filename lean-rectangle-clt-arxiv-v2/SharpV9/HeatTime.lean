import SharpV9.Envelope
import SharpV9.Heat

/-! Transfer the public Gaussian heat equation to independent signed
score variables. The pullback of the score Hessian is computed by
two directional derivatives. No rank condition on A is needed. -/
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

def faceBasis (p : ℕ) : Matrix (Face p) (Fin p) ℝ :=
  Matrix.of fun i j => normalDot i (coordinateDirection j)

def factor (A : Matrix (Fin p) (Fin p) ℝ) := faceBasis p * A

theorem factor_entry (A : Matrix (Fin p) (Fin p) ℝ) (i : Face p) (j : Fin p) :
    factor A i j = normalDot i (fun k => A k j) := by
  cases hi : i.2 <;>
    simp [factor,faceBasis,Matrix.mul_apply,normalDot,coordinateDirection,hi,ite_mul]

theorem signs_line (x : Faces p) (y : Vector p) (j : Fin p) (u : ℝ) :
    x + signs (line y (coordinateDirection j) u) =
    scoreLine (x+signs y) (fun i => faceBasis p i j) u := by
  funext i
  cases hi : i.2 <;>
    simp [faceBasis,signs,normalDot,hi,scoreLine,line] <;> ring

theorem model_translate {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (y z : Vector p) :
    (model hl x).F (y+z) = logistic ℓ (x+signs y + signs z) := by
  simp only [model,F,FaceWeights.F,FaceWeights.T,weights,faceScore,Finset.mem_univ,
    ite_true,logistic,mass,Pi.add_apply,signs,normalDot_add]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

theorem test_as_convolution {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (y : Vector p) :
    (model hl x).convolution (gaussianLaw (Real.sqrt t • A)) y =
      -test ℓ (noise A t) (x+signs y) := by
  have hm : Measurable (fun z => logistic ℓ (x+signs y+z)) :=
    (logistic_continuous ℓ).measurable.comp (measurable_const.add measurable_id)
  rw [test,neg_neg,noise,integral_map signs_continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [FaceSmoother.convolution,shiftIntegral,model_translate hl]
  rfl

theorem first_pullback {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (y : Vector p) (j : Fin p) :
    (model hl x).convolutionFirstDerivative (gaussianLaw (Real.sqrt t • A)) y j =
      -gradValue ℓ (noise A t) (x+signs y) (fun i => faceBasis p i j) := by
  unfold convolutionFirstDerivative coordinatePartial
  simp_rw [test_as_convolution hl,signs_line]
  have h := (test_deriv (noise A t) hl (x+signs y) (fun i => faceBasis p i j) 0).neg.deriv
  rw [show scoreLine (x+signs y) (fun i => faceBasis p i j) 0 = x+signs y by simp [scoreLine]] at h
  exact h

theorem gradValue_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x u v : Faces p) :
    HasDerivAt (fun t => gradValue ℓ ν (scoreLine x v t) u)
      (∑ i, (faceHessian ℓ ν x *ᵥ v) i * u i) 0 := by
  rw [faceHessian_action ν hl]
  unfold gradValue
  apply HasDerivAt.sum
  intro i _
  have h := (density_deriv ν hl x v 0 i).mul_const (u i)
  rw [show scoreLine x v 0 = x by simp [scoreLine]] at h
  exact h

theorem second_pullback {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (j k : Fin p) :
    (model hl x).convolutionSecondDerivative (gaussianLaw (Real.sqrt t • A)) 0 j k =
      -((faceBasis p).transpose * (faceHessian ℓ (noise A t) x * faceBasis p)) j k := by
  unfold convolutionSecondDerivative coordinatePartial
  simp_rw [first_pullback hl,signs_line]
  have h0 : signs (0 : Vector p) = 0 := by funext i; simp [signs,normalDot]
  rw [h0,add_zero]
  rw [(gradValue_deriv (noise A t) hl x (fun i => faceBasis p i j)
    (fun i => faceBasis p i k)).neg.deriv]
  simp only [Matrix.mul_apply,transpose_apply,Matrix.mulVec,dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem pulled_trace (A : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Face p) (Face p) ℝ) :
    (∑ j, ∑ k, (A*A.transpose) j k * ( (faceBasis p).transpose * (H * faceBasis p)) j k) =
      (factor A*(factor A).transpose * H).trace := by
  let B := faceBasis p
  let S := A*A.transpose
  let M := B.transpose*(H*B)
  have e : (∑ j, ∑ k, S j k * M j k) = (S*M).trace := by
    have hs : S.transpose = S := by simp [S,Matrix.transpose_mul]
    rw [show (∑ j, ∑ k, S j k * M j k) = ∑ k, ∑ j, S j k * M j k from Finset.sum_comm]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [show S j k = S k j from congrArg (fun N => N k j) hs]
  rw [e]
  unfold M S B factor
  rw [Matrix.transpose_mul,Matrix.mul_assoc (faceBasis p) A, Matrix.mul_assoc (faceBasis p),
    Matrix.trace_mul_comm (faceBasis p)]
  simp only [Matrix.mul_assoc]

theorem heat_time (A : Matrix (Fin p) (Fin p) ℝ) {ℓ t : ℝ}
    (hl : 0 < ℓ) (ht : 0 < t) (x : Faces p) :
    HasDerivAt (fun r => test ℓ (noise A r) x)
      ((factor A*(factor A).transpose * faceHessian ℓ (noise A t) x).trace/2) t := by
  have h := ((model hl x).hasDerivAt_gaussian_convolution_time A 0 ht).neg
  have h0 : signs (0 : Vector p) = 0 := by funext i; simp [signs,normalDot]
  simp only [test_as_convolution hl,h0,add_zero,neg_neg,second_pullback hl,mul_neg,
    Finset.sum_neg_distrib, pulled_trace] at h
  convert h using 1
  ring
end SharpV9
