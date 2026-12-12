import SharpV9.Peak

/-! When the Gaussian scale is at most r, taking a Gaussian expectation
costs at most the exponential moment of the maximum. -/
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


theorem broad_weight (hp : 1 ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {ℓ r t : ℝ}
    (hl : 0 < ℓ) (hr : ℓ ≤ r) (ht : Real.sqrt t ≤ r)
    (x : Faces p) (i k : Face p) (hk : ∀ j, x j ≤ x k) :
    ℓ * faceDensity ℓ (noise A t) x i ≤
      Real.exp (-|x k|/(2*r))^2 * (2*(p:ℝ)*Real.exp (1/2)) := by
  have hr' := hl.trans_le hr
  let c := Real.exp (-|x k|/(2*r))^2
  have hc : 0 ≤ c := sq_nonneg _
  have hw (z : Vector p) :
      ℓ * weight ℓ (x + signs (Real.sqrt t • z)) i ≤ c * Real.exp (1*‖z‖) := by
    have hz : ‖signs (Real.sqrt t • z)‖ ≤ r*‖z‖ := by
      apply (signs_norm _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    apply (peak_decay hl hr x (signs (Real.sqrt t • z)) i k hk).trans
    unfold c
    rw [sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    apply (div_le_div_of_nonneg_right (add_le_add le_rfl hz) hr'.le).trans
    exact le_of_eq (by field_simp; ring)
  rw [faceDensity_scaled,←integral_const_mul]
  have hi := (gaussianLaw_integrable_exp_norm hp A 1).const_mul c
  apply (integral_mono_of_nonneg
    (ae_of_all _ (fun _ => mul_nonneg hl.le (weight_bounds hl _ _).1.le)) hi
    (ae_of_all _ hw)).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  simpa only [one_pow] using gaussianLaw_integral_exp_norm_le hp A hA 1

theorem min_product {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hh : u*v ≤ C^2) : min u v ≤ C := by
  have h1 : min u v ^ 2 ≤ u*v := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hu hv) hu
  exact le_of_sq_le_sq (h1.trans hh) hC

theorem peak_min {ℓ τ w m x : ℝ} (hl : 0 < ℓ) (hm : 1 ≤ m)
    (hτ : ℓ*τ = 1/m^60) (ht : 0 < τ) (hw : 0 < w)
    (he : ℓ*w ≤ Real.exp x ^ 2 * (m*Real.exp (1/2))) :
    ℓ * min τ w ≤ (Real.exp (1/2)/m^29)*Real.exp x := by
  have hp := zero_lt_one.trans_le hm
  have h1 : 1 ≤ Real.exp (1/2) := Real.one_le_exp (by norm_num)
  have hg := one_le_mul_of_one_le_of_one_le hm h1
  rw [mul_min_of_nonneg _ _ hl.le]
  apply min_product (by positivity) (by positivity) (by positivity)
  rw [hτ]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/m^60)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show m*Real.exp (1/2) ≤ (m*Real.exp (1/2))^2 by nlinarith only [hg])
      (sq_nonneg (Real.exp x))) (by positivity : 0 ≤ 1/m^60)).trans
  exact le_of_eq (by field_simp; ring)

def broadScale (p : ℕ) (ℓ : ℝ) := 2*(ℓ*(2*(p:ℝ))^3)

theorem early_min (hp : 1 ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {ℓ τ t : ℝ} (hl : 0 < ℓ)
    (ha : Admissible ℓ ℓ τ (noise A t)) (ht : t ≤ (ℓ*(2*(p:ℝ))^3)^2)
    (x : Faces p) (i : Face p) :
    min τ (faceDensity ℓ (noise A t) x i) ≤
      (8*Real.exp (1/2)/(2*(p:ℝ))^24)*rateSum (broadScale p ℓ) x := by
  let m := 2*(p:ℝ)
  let r := ℓ*m^3
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hm : 1 ≤ m := by unfold m; linarith
  have hm' := zero_lt_one.trans_le hm
  have hr : ℓ ≤ r := le_mul_of_one_le_right hl.le (one_le_pow₀ hm)
  have hr' := hl.trans_le hr
  have hs : Real.sqrt t ≤ r := (Real.sqrt_le_iff).mpr ⟨hr'.le,ht⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ x ⟨i,Finset.mem_univ _⟩
  have hk' (j) := hk j (Finset.mem_univ _)
  have hw := broad_weight hp A hA hl hr hs x i k hk'
  have h := peak_min hl hm ha.2.2.1 ha.2.1 (density_strict _ hl x i) hw
  apply le_of_mul_le_mul_left _ hl
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (peak_rate (show 0 < 2*r by positivity) hp x k hk')
    (by positivity : 0 ≤ Real.exp (1/2)/m^29)).trans
  apply le_of_eq
  unfold broadScale r m
  have : 0 < (p:ℝ) := by linarith
  field_simp
  ring
end SharpV9
