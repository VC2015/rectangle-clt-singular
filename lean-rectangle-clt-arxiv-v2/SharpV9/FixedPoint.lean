import SharpV9.GroupLaw
import Mathlib.Topology.MetricSpace.Contracting

/-! H.1, Steps 4 and 6. At a fixed time let f be the signed regularized
entropy gradient. Differences of the fixed point equation suffice for
monotonicity in the common shift, including at the initial time. -/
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

open scoped NNReal
open FaceSmoother

abbrev Faces (p : ℕ) := Face p → ℝ

def update (f : Faces p → Faces p) (x y : Faces p) := x + f y

theorem contraction {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    (x : Faces p) : ContractingWith (1/3) (update f x) := by
  refine ⟨by rw [div_lt_iff₀ (by norm_num : (0:ℝ≥0) < 3),one_mul]; norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  rw [update,update,dist_add_left]
  exact hf.dist_le_mul y z

def solve {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f) (x : Faces p) : Faces p :=
  ContractingWith.fixedPoint (update f x) (contraction hf x)

theorem solve_eq {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f) (x : Faces p) :
    solve hf x = x + f (solve hf x) :=
  (contraction hf x).fixedPoint_isFixedPt.symm

theorem solve_unique {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    (x y : Faces p) (hy : y = x + f y) : y = solve hf x :=
  (contraction hf x).fixedPoint_unique hy.symm

theorem solve_lipschitz {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f) :
    LipschitzWith (3/2) (solve hf) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (contraction hf x).fixedPoint_lipschitz_in_map (contraction hf y)
    (C:=dist x y) (fun z => by rw [update,update,dist_add_right])
  apply h.trans
  norm_num
  linarith [dist_nonneg (x:=x) (y:=y)]

theorem solve_residual {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    (x y : Faces p) (i : Face p) :
    |(solve hf x i - solve hf y i) - (x i-y i)| ≤ ‖x-y‖/2 := by
  have he : (solve hf x i - solve hf y i) - (x i-y i) =
      (f (solve hf x) - f (solve hf y)) i := by
    have hx := congrFun (solve_eq hf x) i
    have hy := congrFun (solve_eq hf y) i
    simp only [Pi.add_apply] at hx hy
    rw [Pi.sub_apply]
    linarith only [hx,hy]
  rw [he, ← Real.norm_eq_abs]
  apply (norm_le_pi_norm _ i).trans
  have h1 := hf.dist_le_mul (solve hf x) (solve hf y)
  have h2 := (solve_lipschitz hf).dist_le_mul x y
  simp only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at h1 h2
  linarith only [h1,h2]

def faceInput (s : FaceSmoother p) (x : Vector p) (B v : ℝ) : Faces p :=
  fun j => s.faceScore j x - B*v

def perturbed (s : FaceSmoother p) {f : Faces p → Faces p} (hf : LipschitzWith (1/3) f)
    (B : ℝ) (x : Vector p) (v : ℝ) := solve hf (faceInput s x B v)

theorem perturbed_continuous (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) (B : ℝ) :
    Continuous (fun z : Vector p × ℝ => perturbed s hf B z.1 z.2) := by
  apply (solve_lipschitz hf).continuous.comp
    (f := fun z : Vector p × ℝ => faceInput s z.1 B z.2)
  apply _root_.continuous_pi
  intro j
  simp only [faceInput,faceScore,normalDot]
  split_ifs <;> fun_prop

theorem common_speed (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) {B : ℝ} (hB : 0 < B) (x : Vector p)
    {v w : ℝ} (hv : v ≤ w) (i : Face p) :
    B*(w-v)/2 ≤ perturbed s hf B x v i - perturbed s hf B x w i ∧
    perturbed s hf B x v i - perturbed s hf B x w i ≤ 3*B*(w-v)/2 := by
  have hn : ‖faceInput s x B v - faceInput s x B w‖ ≤ B*(w-v) := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hv))).mpr
    intro j
    simp only [Pi.sub_apply,faceInput,Real.norm_eq_abs]
    rw [show s.faceScore j x-B*v-(s.faceScore j x-B*w) = B*(w-v) by ring]
    exact (abs_of_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hv))).le
  have he := abs_le.mp ((solve_residual hf (faceInput s x B v) (faceInput s x B w) i).trans
    (div_le_div_of_nonneg_right hn (by norm_num)))
  change -(B*(w-v)/2) ≤ perturbed s hf B x v i - perturbed s hf B x w i -
    (s.faceScore i x - B*v - (s.faceScore i x-B*w)) ∧
    perturbed s hf B x v i - perturbed s hf B x w i -
    (s.faceScore i x - B*v - (s.faceScore i x-B*w)) ≤ B*(w-v)/2 at he
  constructor <;> linarith only [he.1,he.2]

theorem perturbed_near (s : FaceSmoother p) {f : Faces p → Faces p}
    (hf : LipschitzWith (1/3) f) {B C : ℝ} (hB : 0 < B)
    (hbd : ∀ y, ‖f y‖ ≤ C*B) (x : Vector p) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (i : Face p) : |perturbed s hf B x v i - s.faceScore i x| ≤ (C+1)*B := by
  have hb := (norm_le_pi_norm (f (solve hf (faceInput s x B v))) i).trans (hbd _)
  rw [Real.norm_eq_abs] at hb
  have he := congrFun (solve_eq hf (faceInput s x B v)) i
  rw [Pi.add_apply] at he
  change perturbed s hf B x v i = s.faceScore i x - B*v + _ at he
  rw [he]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1,mul_le_of_le_one_right hB.le hv.2],
    by linarith [(abs_le.mp hb).2,mul_nonneg hB.le hv.1]⟩
end SharpV9
