import SharpV9.CoreBochner

/-! The logarithmic drift of each face tilt and its negative derivative follow from the two categorical differentiation formulas. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

structure TiltModel (p : ℕ) where
  A : Matrix (Fin p) (Fin p) ℝ
  ℓ : ℝ
  t : ℝ
  x : Faces p
  i : Face p
  hl : 0 < ℓ

variable (m : TiltModel p)

def TiltModel.y := scoreNoise m.A m.t m.x
def TiltModel.W := gaussWeight m.A m.t m.ℓ m.x m.i
def TiltModel.col (j : Fin p) : Faces p := fun k => Real.sqrt m.t * factor m.A k j
def TiltModel.S (v : Faces p) (g : Vector p) := rawScore m.ℓ (m.y g) v m.i / m.ℓ
def TiltModel.D (v w : Faces p) (g : Vector p) := 2/m.ℓ^2 * shareCov m.ℓ (m.y g) v w
def TiltModel.b (j : Fin p) (g : Vector p) := m.S (m.col j) g - g j
def TiltModel.V (j k : Fin p) (g : Vector p) :=
  m.D (m.col k) (m.col j) g + (Pi.single j (1:ℝ) : Vector p) k

theorem model_line (g : Vector p) (j : Fin p) (k : Face p) :
    HasDerivAt (fun s => m.y (unitLine g j s) k) (m.col j k) 0 := by
  have eq : (fun s => m.y (unitLine g j s) k) = fun s : ℝ => m.y g k + s * m.col j k := by
    funext s
    simp only [TiltModel.y,scoreNoise,unitLine,mulVec_add,mulVec_smul,mulVec_single_one,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,transpose_apply,TiltModel.col]
    ring
  rw [eq]
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (m.col j k)).const_add (m.y g k))

theorem model_S_cont (v : Faces p) : Continuous (m.S v) := by
  have hy : Continuous m.y := scoreNoise_cont _ _ _
  have hf := logistic_continuous (p:=p) m.ℓ
  unfold TiltModel.S rawScore meanShift share
  fun_prop

theorem model_D_cont (v w : Faces p) : Continuous (m.D v w) := by
  have hy : Continuous m.y := scoreNoise_cont _ _ _
  have hf := logistic_continuous (p:=p) m.ℓ
  unfold TiltModel.D shareCov meanShift share
  fun_prop

theorem model_drift : TiltDrift m.W m.b := by
  refine ⟨(weight_continuous m.ℓ m.i).comp (scoreNoise_cont _ _ _),
    fun j => (model_S_cont m _).sub (continuous_apply j),?_⟩
  intro j g
  have hd := weight_deriv (x:=fun s => m.y (unitLine g j s)) (model_line m g j) m.ℓ m.i
  rw [unitLine_zero] at hd
  simp only [TiltModel.b,sub_add_cancel,TiltModel.S,TiltModel.W,gaussWeight,←mul_div_assoc]
  exact hd

theorem model_score_deriv (v : Faces p) (j : Fin p) :
    DirDiff j (m.S v) (fun g => -m.D v (m.col j) g) := by
  intro g
  have hd := mean_deriv (x:=fun s => m.y (unitLine g j s)) (model_line m g j) m.ℓ v
  rw [unitLine_zero] at hd
  convert (((hd.const_mul 2).const_sub (v m.i)).div_const m.ℓ) using 1
  unfold TiltModel.D
  ring

theorem model_V_cont (j k : Fin p) : Continuous (m.V j k) :=
  (model_D_cont m _ _).add continuous_const

theorem model_b_deriv (j k : Fin p) : DirDiff j (m.b k) (fun g => -m.V j k g) := by
  intro g
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single j (1:ℝ) : Vector p) k)).const_add (g k)
  rw [one_mul] at hd
  convert (model_score_deriv m (m.col k) j g).sub hd using 1
  unfold TiltModel.V
  ring

end SharpV9
