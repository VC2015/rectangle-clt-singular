import RectangleCLT.Statement
import RectangleCLT.Optimization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Appendix H, Step 2. Average the exponential potential over the finite
Boolean cube. No probabilistic tail inequality is needed as an input. -/
noncomputable section
namespace SharpV9
open RectangleCLT
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {n p : ℕ}

def signedSum (a : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, if s i then a i else -a i

theorem sign_mgf (a : Fin n → ℝ) (t : ℝ) :
    (∑ s : Fin n → Bool, Real.exp (t*signedSum a s)) ≤
      (2:ℝ)^n * Real.exp (t^2/2 * ∑ i, a i ^ 2) := by
  let f := fun (i : Fin n) (b : Bool) => Real.exp (t * (if b then a i else -a i))
  have he (s : Fin n → Bool) : Real.exp (t*signedSum a s) = ∏ i, f i (s i) := by
    rw [signedSum, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  calc
    _ ≤ ∏ i, 2*Real.exp (t^2/2*a i^2) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      intro i _
      have h := Real.cosh_le_exp_half_sq (t*a i)
      rw [Real.cosh_eq] at h
      simp only [Fintype.sum_bool, f, if_true, Bool.false_eq_true, if_false,mul_neg]
      rw [show t^2/2*a i^2=(t*a i)^2/2 by ring]
      linarith
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum,Finset.mul_sum]

theorem log_card_lt (hp : 1 ≤ p) :
    2*((2*p:ℕ):ℝ) < Real.exp (2*dimensionLog p) := by
  have hpr : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]
  unfold dimensionLog
  rw [two_mul (Real.log _), Real.exp_add,Real.exp_log (by positivity)]
  push_cast
  have h : 2*(p:ℝ) < Real.exp 1*p := by gcongr
  nlinarith only [h,mul_lt_mul_of_pos_right h (by positivity : 0 < Real.exp 1*(p:ℝ)),
    mul_lt_mul_of_pos_left h (by positivity : 0 < 2*(p:ℝ)),hpr]

theorem balanced_signs (hp : 1 ≤ p) (v : Fin (2*p) → Fin n → ℝ)
    (hv : ∀ j, (∑ i, v j i ^ 2)*dimensionLog p ≤ 1/36) :
    ∃ s : Fin n → Bool, ∀ j, |signedSum (v j) s| ≤ 1/3 := by
  let L := dimensionLog p
  have hL : 0 < L := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  let t := 12*L
  have ht : 0 < t := by dsimp [t]; positivity
  let F := fun (s : Fin n → Bool) (j : Fin (2*p)) =>
    Real.exp (t*signedSum (v j) s) + Real.exp ((-t)*signedSum (v j) s)
  have hcol (j : Fin (2*p)) : ∑ s, F s j ≤ 2*((2:ℝ)^n*Real.exp (2*L)) := by
    have hh : t^2/2 * ∑ i, v j i ^ 2 ≤ 2*L := by
      dsimp only [t]
      linarith only [mul_le_mul_of_nonneg_left (show (∑ i, v j i ^ 2)*L ≤ 1/36 from hv j) hL.le]
    have h' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by positivity : 0 ≤ (2:ℝ)^n)
    dsimp only [F]
    rw [Finset.sum_add_distrib,two_mul]
    apply add_le_add ((sign_mgf (v j) t).trans h')
    exact (sign_mgf (v j) (-t)).trans (by rw [neg_sq]; exact h')
  have hsum : (∑ s, ∑ j, F s j) < ∑ _s : Fin n → Bool, Real.exp (4*L) := by
    rw [Finset.sum_comm]
    apply lt_of_le_of_lt (Finset.sum_le_sum fun j _ => hcol j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    rw [show 4*L=2*L+2*L by ring,Real.exp_add]
    have hh := mul_lt_mul_of_pos_right (show 2*((2*p:ℕ):ℝ) < Real.exp (2*L) from log_card_lt hp)
      (show 0 < (2:ℝ)^n*Real.exp (2*L) by positivity)
    linarith only [hh]
  by_contra! h
  apply not_le_of_gt hsum
  apply Finset.sum_le_sum
  intro s _
  obtain ⟨j,hj⟩ := h s
  apply le_trans _ (Finset.single_le_sum (f := F s)
    (fun k _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ j))
  have hm := mul_lt_mul_of_pos_left hj ht
  dsimp only [F]
  rcases le_total 0 (signedSum (v j) s) with hpos|hneg
  · rw [abs_of_nonneg hpos] at hm
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by dsimp only [t] at *; linarith)) (Real.exp_pos _).le
  · rw [abs_of_nonpos hneg] at hm
    exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by dsimp only [t] at *; linarith))

theorem variance_partition (hp : 1 ≤ p) (v : Fin (2*p) → Fin n → ℝ) {δ : ℝ}
    (hs : δ^2 * dimensionLog p ≤ 1/36) (hv : ∀ j i, v j i ∈ Set.Icc 0 (δ^2))
    (hu : ∀ j, ∑ i, v j i = 1) :
    ∃ s : Fin n → Bool, ∀ j, ∀ b : Bool,
      (∑ i, if s i = b then v j i else 0) ∈ Set.Icc (1/3:ℝ) (2/3) := by
  have hsq (j) : (∑ i, v j i ^ 2)*dimensionLog p ≤ 1/36 := by
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (log_exp_mul_nat_ge_one hp))
    calc
      _ ≤ ∑ i, δ^2 * v j i := Finset.sum_le_sum fun i _ => by
        rw [sq (v j i)]
        exact mul_le_mul_of_nonneg_right (hv j i).2 (hv j i).1
      _ = _ := by rw [← Finset.mul_sum,hu j,mul_one]
  obtain ⟨s,hh⟩ := balanced_signs hp v hsq
  refine ⟨s, ?_⟩
  intro j
  let f := fun b : Bool => ∑ i, if s i = b then v j i else 0
  have he : f true + f false = 1 := by
    dsimp only [f]
    rw [← Finset.sum_add_distrib, ← hu j]
    exact Finset.sum_congr rfl fun i _ => by cases h : s i <;> simp
  have hd : f true - f false = signedSum (v j) s := by
    dsimp only [f,signedSum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases h : s i <;> simp
  have h1 := abs_le.mp (hh j)
  intro b
  change f b ∈ Set.Icc (1/3:ℝ) (2/3)
  cases b <;> constructor <;> linarith only [he,hd,h1.1,h1.2]
end SharpV9
