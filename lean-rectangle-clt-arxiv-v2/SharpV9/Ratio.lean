import SharpV9.Smoothing

/-! Direct ratio estimates for the regularized entropy gradient.
All signs of λ are allowed, including at t=0. -/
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

theorem mass_translate {ℓ : ℝ} (hl : 0 < ℓ) (x y z : Faces p) :
    mass ℓ (x+z) ≤ Real.exp (‖x-y‖/ℓ) * mass ℓ (y+z) := by
  unfold mass
  rw [mul_add,mul_one,Finset.mul_sum]
  apply add_le_add (Real.one_le_exp (by positivity))
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.exp_add,Real.exp_le_exp,← add_div,div_le_div_iff_of_pos_right hl,Pi.add_apply,Pi.add_apply]
  have he := norm_le_pi_norm (x-y) i
  rw [Pi.sub_apply,Real.norm_eq_abs] at he
  linarith only [(abs_le.mp he).2]

theorem weight_translate {ℓ : ℝ} (hl : 0 < ℓ) (x y z : Faces p) (i : Face p) :
    weight ℓ (x+z) i ≤ Real.exp (3*(‖x-y‖/ℓ)) * weight ℓ (y+z) i := by
  let r := ‖x-y‖/ℓ
  have hm : logistic ℓ (x+z) ≤ Real.exp r * logistic ℓ (y+z) := by
    rw [logistic,logistic,←mul_div_assoc,mul_one,
      div_le_div_iff₀ (mass_pos _ _) (mass_pos _ _),one_mul]
    simpa only [norm_sub_rev y x,r] using mass_translate hl y x z
  have he : Real.exp ((x+z) i / ℓ) ≤ Real.exp r * Real.exp ((y+z) i / ℓ) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold r
    rw [←add_div,div_le_div_iff_of_pos_right hl,Pi.add_apply,Pi.add_apply]
    have hd := norm_le_pi_norm (x-y) i
    rw [Pi.sub_apply,Real.norm_eq_abs] at hd
    linarith only [(abs_le.mp hd).2]
  have hs := pow_le_pow_left₀ (logistic_bounds ℓ (x+z)).1.le hm 2
  have hb := mul_le_mul he hs (sq_nonneg _) (by positivity)
  apply (div_le_div_of_nonneg_right hb hl.le).trans
  rw [weight,show 3*(‖x-y‖/ℓ) = r + (r+r) by unfold r; ring,Real.exp_add, Real.exp_add]
  exact le_of_eq (by ring)

theorem density_translate (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x y : Faces p) (i : Face p) :
    faceDensity ℓ ν x i ≤ Real.exp (3*(‖x-y‖/ℓ)) * faceDensity ℓ ν y i := by
  unfold faceDensity
  rw [← integral_const_mul]
  exact integral_mono (weight_integrable ν hl x i) ((weight_integrable ν hl y i).const_mul _)
    (fun z => weight_translate hl x y z i)

def logSlope (ℓ β τ : ℝ) (ν : Measure (Faces p)) (x : Faces p) (i : Face p) :=
  Real.log (β * (faceDensity ℓ ν x i + τ))

def perturb (ℓ β τ l : ℝ) (ν : Measure (Faces p)) (x : Faces p) : Faces p :=
  fun i => l * logSlope ℓ β τ ν x i

theorem logSlope_diff (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ)
    (x y : Faces p) (i : Face p) :
    logSlope ℓ β τ ν x i - logSlope ℓ β τ ν y i ≤ 3*(‖x-y‖/ℓ) := by
  have hx := (faceDensity_bounds ν hl x i).1
  have hy := (faceDensity_bounds ν hl y i).1
  let r := 3*(‖x-y‖/ℓ)
  have hr : τ ≤ Real.exp r * τ := le_mul_of_one_le_left ht.le
    (Real.one_le_exp (by unfold r; positivity))
  have h : β*(faceDensity ℓ ν x i+τ) ≤ Real.exp r * (β*(faceDensity ℓ ν y i+τ)) := by
    rw [mul_left_comm (Real.exp r),mul_add (Real.exp r)]
    exact mul_le_mul_of_nonneg_left (add_le_add (density_translate ν hl x y i) hr) hb.le
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_mul (Real.exp_pos r).ne' (by positivity),Real.log_exp] at e
  exact sub_le_iff_le_add.mpr e

theorem perturb_lipschitz (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ)
    (hd : |l| ≤ ℓ/9) :
    LipschitzWith (1/3) (perturb ℓ β τ l ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h : |logSlope ℓ β τ ν x i - logSlope ℓ β τ ν y i| ≤ 3*(‖x-y‖/ℓ) := by
    refine abs_sub_le_iff.mpr ⟨logSlope_diff ν hl hb ht x y i, ?_⟩
    rw [norm_sub_rev]
    exact logSlope_diff ν hl hb ht y x i
  rw [Pi.sub_apply,perturb,perturb,Real.norm_eq_abs,←mul_sub,abs_mul]
  exact (mul_le_mul hd h (abs_nonneg _) (by positivity)).trans (by
    exact le_of_eq (by field_simp; ring))

end SharpV9
