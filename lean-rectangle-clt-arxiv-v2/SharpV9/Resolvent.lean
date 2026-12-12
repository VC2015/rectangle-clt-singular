import SharpV9.Ridge

/-! Appendix H, Step 4. The trace comparison follows by completing squares
twice, without invoking a spectral-radius estimate or choosing eigenvectors. -/
noncomputable section
namespace SharpV9
open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem row_energy (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (hs : T.IsSymm) (hr : ∀ i, ∑ j, |T i j| ≤ d i/3) (x : ι → ℝ) :
    |x ⬝ᵥ (T *ᵥ x)| ≤ x ⬝ᵥ ((diagonal d) *ᵥ x) / 3 := by
  let e := fun i j => |T i j| * (x i)^2
  have hpoint (i j) : |x i * (T i j * x j)| ≤ (e i j + e j i)/2 := by
    dsimp [e]
    rw [hs.apply i j,abs_mul,abs_mul]
    have h := mul_le_mul_of_nonneg_left (sq_nonneg (|x i|-|x j|)) (abs_nonneg (T i j))
    nlinarith only [h,congrArg (fun t => |T i j| * t) (sq_abs (x i)),
      congrArg (fun t => |T i j| * t) (sq_abs (x j))]
  have hrow (i) : ∑ j, e i j ≤ x i * (((diagonal d) *ᵥ x) i)/3 := by
    dsimp [e]
    rw [← Finset.sum_mul,mulVec_diagonal]
    linarith only [mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (x i))]
  calc
    _ = |∑ i, ∑ j, x i * (T i j * x j)| := by
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (e i j + e j i)/2 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hpoint i j)
    _ = ∑ i, ∑ j, e i j := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      rw [show (∑ i, ∑ j, e j i) = ∑ i, ∑ j, e i j from Finset.sum_comm]
      ring
    _ ≤ _ := by rw [dotProduct,Finset.sum_div]; exact Finset.sum_le_sum fun i _ => hrow i

omit [DecidableEq ι] in
theorem sym_swap {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec,← vecMul_transpose A x,hA.eq,dotProduct_comm]

omit [DecidableEq ι] in
theorem dual_square {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (ha : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (x y : ι → ℝ) :
    4 * (y ⬝ᵥ (A *ᵥ x)) ≤ 4 * (x ⬝ᵥ (A *ᵥ x)) + y ⬝ᵥ (A *ᵥ y) := by
  have h := ha (x+x-y)
  simp only [mulVec_sub,mulVec_add,sub_dotProduct,add_dotProduct,dotProduct_sub,dotProduct_add] at h
  rw [sym_swap hA x y] at h
  linarith

/-- Compare inverse forms on each column of H R. P is diagonal and
T = λ H. The equations specify inverse actions, so no rank hypothesis on R
or invertibility of the unregularized density matrix is introduced. -/
theorem inverse_compare (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (hs : T.IsSymm) (hr : ∀ i, ∑ j, |T i j| ≤ d i/3)
    (x y z : ι → ℝ) (hx : (diagonal d-T) *ᵥ x = z) (hy : diagonal d *ᵥ y = z) :
    0 ≤ z ⬝ᵥ y ∧ z ⬝ᵥ y / 2 ≤ z ⬝ᵥ x ∧ z ⬝ᵥ x ≤ 2*(z ⬝ᵥ y) := by
  let P := diagonal d
  let A := P-T
  have hp : P.IsSymm := isSymm_diagonal _
  have ha : A.IsSymm := hp.sub hs
  have hb (v : ι → ℝ) :
      0 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v)/2 ≤ v ⬝ᵥ (A *ᵥ v) ∧
      v ⬝ᵥ (A *ᵥ v) ≤ 2*(v ⬝ᵥ (P *ᵥ v)) := by
    have h := row_energy d T hs hr v
    change |v ⬝ᵥ (T *ᵥ v)| ≤ v ⬝ᵥ (P *ᵥ v)/3 at h
    have h1 := (abs_le.mp h).1
    have h2 := (abs_le.mp h).2
    dsimp only [A]
    rw [sub_mulVec,dotProduct_sub]
    constructor
    · linarith
    constructor <;> linarith
  have h1 := dual_square ha (fun v => (div_nonneg (hb v).1 (by norm_num : (0:ℝ) ≤ 2)).trans (hb v).2.1) x y
  have h2 := dual_square hp (fun v => (hb v).1) y x
  have h3 := (hb x).2.1
  have h4 := (hb y).2.2
  have h5 := (hb y).1
  change A *ᵥ x = z at hx
  change P *ᵥ y = z at hy
  rw [hx] at h1 h3
  rw [hy] at h2 h4 h5
  rw [dotProduct_comm z x,dotProduct_comm z y]
  exact ⟨h5,by linarith,by linarith⟩

omit [DecidableEq ι] in
theorem trace_columns (V : Matrix ι (Fin r) ℝ) (A : Matrix ι ι ℝ) :
    (V.transpose * A * V).trace = ∑ j, (fun i => V i j) ⬝ᵥ (A *ᵥ (fun i => V i j)) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.mulVec,dotProduct]

theorem trace_compare (d : ι → ℝ) (T M N : Matrix ι ι ℝ)
    (V : Matrix ι (Fin r) ℝ) (hs : T.IsSymm) (hr : ∀ i, ∑ j, |T i j| ≤ d i/3)
    (hM : (diagonal d - T)*M = 1) (hN : diagonal d*N = 1) :
    0 ≤ (V.transpose*N*V).trace ∧
    (V.transpose*N*V).trace/2 ≤ (V.transpose*M*V).trace ∧
    (V.transpose*M*V).trace ≤ 2*(V.transpose*N*V).trace := by
  have h (z : ι → ℝ) := inverse_compare d T hs hr (M *ᵥ z) (N *ᵥ z) z
    (by rw [mulVec_mulVec,hM,one_mulVec]) (by rw [mulVec_mulVec,hN,one_mulVec])
  rw [trace_columns,trace_columns,Finset.sum_div,Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun j _ => (h _).1,
    Finset.sum_le_sum fun j _ => (h _).2.1,Finset.sum_le_sum fun j _ => (h _).2.2⟩
end SharpV9
