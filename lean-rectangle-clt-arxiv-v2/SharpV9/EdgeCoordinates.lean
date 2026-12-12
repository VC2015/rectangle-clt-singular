import SharpV9.EdgeGamma

/-! Identify the mixed derivative with the ordered soft pair mass in v1.
The diagonal has zero angular weight and can stay in both sums. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open RectangleCLT.Companion.SignedSurface
variable {p m n r : ℕ}

theorem factor_unit (A : Matrix (Fin p) (Fin p) ℝ) (hd : ∀ i, corr A i i = 1)
    (i : Face p) : vectorNormSq (factor A i) = 1 := by
  simpa only [vectorNormSq,corr,Matrix.mul_apply,Matrix.transpose_apply,pow_two] using hd i

theorem score_coordinate (A : Matrix (Fin p) (Fin p) ℝ) (y : Faces p) (σ : ℝ)
    (g : Vector p) (i : Face p) :
    faceDot (factor A i) (0+σ • g) - -y i = (y + σ • (factor A).mulVec g) i := by
  simp only [Pi.zero_apply,zero_add,faceDot,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.mulVec,
    dotProduct,Finset.mul_sum,sub_neg_eq_add]
  rw [add_comm]
  exact congrArg (y i + ·) (Finset.sum_congr rfl (fun _ _ => by ring))

theorem null_reindex (A : Matrix (Fin p) (Fin p) ℝ) (f : Fin m ≃ Face p)
    (y : Faces p) (h t : ℝ) (g : Vector p) :
    logisticNullWeight (fun i => factor A (f i)) (fun i => -y (f i)) h (0+Real.sqrt t • g) =
      logistic h (scoreNoise A t y g) := by
  unfold logisticNullWeight logistic mass scoreNoise
  simp_rw [score_coordinate]
  rw [f.sum_comp (fun i => Real.exp ((y + Real.sqrt t • (factor A).mulVec g) i / h))]

def softEntry (h : ℝ) (x : Faces p) (i j : Face p) :=
  logistic h x * share h x i * share h x j

theorem soft_reindex (A : Matrix (Fin p) (Fin p) ℝ) (f : Fin m ≃ Face p)
    (y : Faces p) (h t : ℝ) (g : Vector p) (i j : Fin m) :
    let u := fun k => factor A (f k)
    let a := fun k => -y (f k)
    let x := (0:Vector p)+Real.sqrt t • g
    logisticNullWeight u a h x * logisticFaceWeight u a h x i * logisticFaceWeight u a h x j =
      softEntry h (scoreNoise A t y g) (f i) (f j) := by
  dsimp only [logisticFaceWeight,softEntry,share]
  rw [null_reindex,score_coordinate,score_coordinate]
  rfl

theorem soft_nonneg (h : ℝ) (x : Faces p) (i j : Face p) : 0 ≤ softEntry h x i j := by
  have hh := (logistic_bounds h x).1
  unfold softEntry share
  positivity

theorem pair_pull (A : Matrix (Fin p) (Fin p) ℝ) (y : Faces p) (h t : ℝ)
    {i j : Face p} (hne : i ≠ j) :
    pairD h (noise A t) y i j = 2/h^2 *
      ∫ g, softEntry h (scoreNoise A t y g) i j ∂standardGaussian p := by
  have hc : Continuous (fun x => 2 * weight h x i * share h x j / h) := by
    have h1 := weight_continuous h i
    have h2 := logistic_continuous (p:=p) h
    unfold share
    fun_prop
  rw [pairD_formula _ _ _ hne,noise_pull A t y hc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  unfold softEntry share weight
  ring

theorem pair_angle_le (A : Matrix (Fin p) (Fin p) ℝ) (hd : ∀ i, corr A i i = 1)
    (y : Faces p) (h t : ℝ) (i j : Face p) :
    (1-corr A i j)*Real.sqrt (1+corr A i j)*pairD h (noise A t) y i j ≤
      2/h^2 * (correlationAngleWeight (corr A i j) *
        ∫ g, softEntry h (scoreNoise A t y g) i j ∂standardGaussian p) := by
  have hn : 0 ≤ (∫ g, softEntry h (scoreNoise A t y g) i j ∂standardGaussian p) :=
    integral_nonneg fun _ => soft_nonneg _ _ _ _
  by_cases he : i = j
  · subst j
    simp [hd,correlationAngleWeight]
  rw [pair_pull _ _ _ _ he,←mul_assoc,mul_comm _ (2/h^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (angle_bound (corr_bounds A hd i j).1 (corr_bounds A hd i j).2) hn) (by positivity)
end SharpV9
