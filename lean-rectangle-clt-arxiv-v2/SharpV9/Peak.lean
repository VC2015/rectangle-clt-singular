import SharpV9.Late

/-! The narrow logistic weight decays on both sides of the maximum.
An enlarged bandwidth will let us use the joint window bound directly. -/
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


theorem peak_term (ℓ : ℝ) (x : Faces p) (i : Face p) :
    Real.exp (x i/ℓ) ≤ mass ℓ x := by
  exact (Finset.single_le_sum (f:=fun j => Real.exp (x j/ℓ))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem weight_decay {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (i k : Face p) :
    ℓ * weight ℓ x i ≤ Real.exp (x i/ℓ) ∧
    ℓ * weight ℓ x i ≤ Real.exp (-(x k)/ℓ) := by
  rw [weight,mul_div_cancel₀ _ hl.ne']
  have hm := mass_pos ℓ x
  constructor
  · exact mul_le_of_le_one_right (Real.exp_pos _).le
      (pow_le_one₀ (logistic_bounds _ _).1.le (logistic_bounds _ _).2)
  · rw [neg_div,Real.exp_neg,logistic,one_div,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul (peak_term ℓ x i) (peak_term ℓ x k) (Real.exp_pos _).le hm.le
      |>.trans (le_of_eq (sq _).symm)

theorem peak_decay {ℓ r : ℝ} (hl : 0 < ℓ) (hr : ℓ ≤ r) (x z : Faces p) (i k : Face p)
    (hk : ∀ j, x j ≤ x k) :
    ℓ * weight ℓ (x+z) i ≤ Real.exp ((-|x k|+‖z‖)/r) := by
  have hz (j : Face p) : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
  have h : ℓ * weight ℓ (x+z) i ≤ Real.exp ((-|x k|+‖z‖)/ℓ) := by
    obtain ⟨h1,h2⟩ := weight_decay hl (x+z) i k
    by_cases hx : 0 ≤ x k
    · rw [abs_of_nonneg hx]
      exact h2.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by rw [Pi.add_apply]; linarith [(abs_le.mp (hz k)).1]) hl.le))
    · rw [abs_of_neg (lt_of_not_ge hx)]
      exact h1.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by rw [Pi.add_apply]; linarith [hk i,(abs_le.mp (hz i)).2]) hl.le))
  by_cases hu : 0 ≤ -|x k|+‖z‖
  · apply le_trans _ (Real.one_le_exp (div_nonneg hu (hl.le.trans hr)))
    simpa only [mul_one_div,div_self hl.ne'] using
      (mul_le_mul_of_nonneg_left (weight_bounds hl (x+z) i).2 hl.le)
  · apply h.trans
    rw [Real.exp_le_exp,div_le_div_iff₀ hl (hl.trans_le hr)]
    exact mul_le_mul_of_nonpos_left hr (le_of_not_ge hu)

theorem face_count (p : ℕ) : (Fintype.card (Face p) : ℝ) = 2*(p:ℝ) := by
  simp [Fintype.card_prod,mul_comm]

theorem peak_rate {a : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (x : Faces p) (k : Face p)
    (hk : ∀ j, x j ≤ x k) :
    Real.exp (-|x k|/a) ≤ 4*(2*(p:ℝ))^2 * (a * rateSum a x) := by
  let m := 2*(p:ℝ)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hm : 1 ≤ m := by unfold m; linarith
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let u := Real.exp (x k/a)
  have hu : 0 < u := Real.exp_pos _
  have hsum : mass a x ≤ 1+m*u := by
    unfold mass
    apply add_le_add le_rfl
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hk j) ha.le))).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,face_count]
  have hmass := mass_pos a x
  have hmin : Real.exp (-|x k|/a) * (mass a x)^2 ≤ 4*m^2*u := by
    by_cases h : 0 ≤ x k
    · have h1 : 1 ≤ u := Real.one_le_exp (div_nonneg h ha.le)
      have hg : mass a x ≤ 2*m*u := by
        linarith only [hsum,one_le_mul_of_one_le_of_one_le hm h1]
      rw [abs_of_nonneg h,neg_div,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ hu]
      exact (pow_le_pow_left₀ hmass.le hg 2).trans (le_of_eq (by unfold u; ring))
    · have h1 : u ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge h) ha.le)
      have hg : mass a x ≤ 2*m := by
        linarith only [hsum,hm,mul_le_of_le_one_right hm'.le h1]
      rw [abs_of_neg (lt_of_not_ge h),neg_neg]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmass.le hg 2) hu.le).trans
        (le_of_eq (by unfold u; ring))
  have hw : weight a x k ≤ rateSum a x := by
    rw [←weight_sum]
    exact Finset.single_le_sum (f:=weight a x) (fun j _ => (weight_bounds ha _ _).1.le)
      (Finset.mem_univ k)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw ha.le)
    (by positivity : 0 ≤ 4*(2*(p:ℝ))^2))
  rw [weight,mul_div_cancel₀ _ ha.ne',logistic,one_div,inv_pow,←div_eq_mul_inv,
    ←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact hmin
end SharpV9
