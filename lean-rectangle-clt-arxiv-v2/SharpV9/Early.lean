import SharpV9.Broad

/-! The first interval has length at most (ℓ m³)². After summation,
the reciprocal of this length multiplies a single broader logistic rate. -/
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

theorem factor_column (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) (j : Fin p) :
    ‖fun i => factor A i j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have he := hA i.1
  rw [Matrix.mul_apply] at he
  simp only [Matrix.transpose_apply,←sq] at he
  have hs : (A i.1 j)^2 ≤ 1 := by
    rw [←he]
    exact Finset.single_le_sum (f:=fun k => (A i.1 k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have ha : |A i.1 j| ≤ 1 := le_of_sq_le_sq (by simpa only [sq_abs,one_pow] using hs) zero_le_one
  cases hi : i.2 <;> simpa [factor_entry,FaceSmoother.normalDot,hi,Real.norm_eq_abs] using ha

theorem loss_of_row {ℓ a w τ : ℝ} (hl : 0 < ℓ) (hw : 0 < w) (ht : 0 < τ)
    (hh : |a| ≤ w*(3/ℓ)) :
    lossTerm w τ a ≤ (9/ℓ^2)*min τ w := by
  have hs : a^2 ≤ (w*(3/ℓ))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) hh 2
  have he : τ*w/(w+τ) ≤ min τ w := by
    apply le_min <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 9/ℓ^2))
  unfold lossTerm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs ht.le)
    (show 0 ≤ w*(w+τ) by positivity)).trans
  exact le_of_eq (by field_simp; ring)

theorem early_face (hp : 1 ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {ℓ τ t : ℝ} (hl : 0 < ℓ)
    (ha : Admissible ℓ ℓ τ (noise A t)) (ht : t ≤ (ℓ*(2*(p:ℝ))^3)^2)
    (x : Faces p) (i : Face p) (j : Fin p) :
    lossTerm (faceDensity ℓ (noise A t) x i) τ
      ((faceHessian ℓ (noise A t) x * factor A) i j) ≤
      (9/ℓ^2) * ((8*Real.exp (1/2)/(2*(p:ℝ))^24)*rateSum (broadScale p ℓ) x) := by
  have hw := density_strict (noise A t) hl x i
  have h := hessian_bound (noise A t) hl x (fun i => factor A i j) i
  apply le_trans _ (mul_le_mul_of_nonneg_left (early_min hp A hA hl ha ht x i)
    (by positivity : 0 ≤ 9/ℓ^2))
  apply loss_of_row hl hw ha.2.1
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (factor_column A hA j)) hl.le) hw.le)

def timeScale (p : ℕ) (ℓ : ℝ) := (ℓ*(2*(p:ℝ))^3)^2
def earlyFactor (p : ℕ) (ℓ : ℝ) := 72*Real.exp (1/2)/timeScale p ℓ

theorem timeScale_pos (hp : 1 ≤ p) {ℓ : ℝ} (hl : 0 < ℓ) : 0 < timeScale p ℓ := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold timeScale
  positivity

theorem broadScale_pos (hp : 1 ≤ p) {ℓ : ℝ} (hl : 0 < ℓ) : 0 < broadScale p ℓ := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold broadScale
  positivity

theorem early_total {m ℓ x r : ℝ} (hm : 1 ≤ m) (hx : x ≤ m) (hl : 0 < ℓ)
    (hr : 0 ≤ r) :
    m * (x * ((9/ℓ^2) * ((8*Real.exp (1/2)/m^24)*r))) ≤
      72*Real.exp (1/2)/(ℓ*m^3)^2*r := by
  have hm' := zero_lt_one.trans_le hm
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity :
    0 ≤ (9/ℓ^2)*((8*Real.exp (1/2)/m^24)*r))) hm'.le).trans
  have he : m*(m*((9/ℓ^2)*((8*Real.exp (1/2)/m^24)*r))) =
      (72*Real.exp (1/2)/(ℓ*m^3)^2*r)/m^16 := by field_simp; ring
  rw [he]
  exact div_le_self (by positivity) (one_le_pow₀ hm)

theorem early_mask (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hp : 1 ≤ p) (hA : ∀ j, (A*A.transpose) j j = 1)
    {τ l t : ℝ} (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (ha : Admissible s.bandwidth s.bandwidth τ (noise A t))
    (hm : t ≤ timeScale p s.bandwidth) (z : Vector p) (v : ℝ) :
    let y := solvedAt A s.bandwidth_pos s.bandwidth_pos ht hd t (maskInput s t z v)
    maskLoss s A s.bandwidth_pos ht hd t z v ≤
      earlyFactor p s.bandwidth * rateSum (broadScale p s.bandwidth) y := by
  intro y
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => early_face hp A hA s.bandwidth_pos ha hm y i j))).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,face_count,Fintype.card_fin]
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  exact early_total (by linarith : 1 ≤ 2*(p:ℝ)) (by linarith : (p:ℝ) ≤ 2*(p:ℝ))
    s.bandwidth_pos (rate_bounds (broadScale_pos hp s.bandwidth_pos) y).1

end SharpV9
