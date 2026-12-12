import SharpV9.Marginal

/-! The same pair (β, τ) must work over the entire time interval.
The first choice works at time zero. The other uses the Gaussian
marginal estimate and stays uniform as the bandwidth tends to zero. -/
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


def Admissible (ℓ β τ : ℝ) (ν : Measure (Faces p)) : Prop :=
  0 < β ∧ 0 < τ ∧ β*τ = 1/(2*(p:ℝ))^60 ∧
  ∀ x i, β*faceDensity ℓ ν x i ≤ 4*(2*(p:ℝ))^3

theorem regularize_interval (hp : 1 ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1)
    {ℓ b c : ℝ} (hl : 0 < ℓ)
    (hbc : c ≤ (ℓ*(2*(p:ℝ))^3)^2 ∨ (1/(2*(p:ℝ))^3)^2 ≤ b) :
    ∃ β τ : ℝ, ((β = ℓ ∧ c ≤ (ℓ*(2*(p:ℝ))^3)^2) ∨
      (β = 1 ∧ (1/(2*(p:ℝ))^3)^2 ≤ b)) ∧
      ∀ t ∈ Icc b c, Admissible ℓ β τ (noise A t) := by
  have hpr : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  let m := 2*(p:ℝ)
  have hm : 1 ≤ m := by unfold m; linarith
  have hm3 := one_le_pow₀ hm (n:=3)
  rcases hbc with h|h
  · refine ⟨ℓ,(1/m^60)/ℓ,Or.inl ⟨rfl,h⟩,fun t _ =>
      ⟨hl,by positivity,mul_div_cancel₀ _ hl.ne',?_⟩⟩
    intro x i
    apply (mul_le_mul_of_nonneg_left (faceDensity_bounds (noise A t) hl x i).2 hl.le).trans
    rw [mul_div_cancel₀ _ hl.ne']
    change 1 ≤ 4*m^3
    linarith
  · refine ⟨1,1/m^60,Or.inr ⟨rfl,h⟩,?_⟩
    intro t ht
    refine ⟨zero_lt_one,by positivity,one_mul _,?_⟩
    intro x i
    have ht' : (1/m^3)^2 ≤ t := h.trans ht.1
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht'
    have hr := Real.sqrt_le_sqrt ht'
    rw [Real.sqrt_sq (by positivity)] at hr
    have hi : 1/Real.sqrt t ≤ m^3 := (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hr)
    rw [one_mul]
    apply (faceDensity_gaussian A hA ht0 hl x i).trans
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      hi (by positivity) (by norm_num)

theorem slope_bound (hp : 1 ≤ p) {ℓ β τ : ℝ} {ν : Measure (Faces p)}
    (ha : Admissible ℓ β τ ν) (x : Faces p) (i : Face p)
    {v : ℝ} (hv : v ∈ Icc 0 (faceDensity ℓ ν x i)) :
    |Real.log (β*(v+τ))| ≤ 60*dimensionLog p := by
  obtain ⟨hb,ht,he,hv'⟩ := ha
  have hpr : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  let m := 2*(p:ℝ)
  have hm : 1 ≤ m := by unfold m; linarith
  have hlog : Real.log m ≤ dimensionLog p := by
    have hx : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hx (by positivity))
  have hv0 := hv.1
  have low : 1/m^60 ≤ β*(v+τ) := by
    rw [mul_add,he]
    exact le_add_of_nonneg_left (by positivity)
  have high : β*(v+τ) ≤ 5*m^3 := by
    have h1 : β*v ≤ 4*m^3 := (mul_le_mul_of_nonneg_left hv.2 hb.le).trans (hv' x i)
    have h2 : 1/m^60 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hm)
    rw [mul_add,he]
    change β*v + 1/m^60 ≤ 5*m^3
    linarith [one_le_pow₀ hm (n:=3)]
  apply abs_le.mpr
  constructor
  · apply le_trans _ (Real.log_le_log (by positivity) low)
    rw [one_div,Real.log_inv,Real.log_pow]
    push_cast
    linarith
  · apply (Real.log_le_log (by positivity) high).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),show 1 ≤ dimensionLog p from log_exp_mul_nat_ge_one hp]

theorem perturb_bound (hp : 1 ≤ p) {ℓ β τ l : ℝ} {ν : Measure (Faces p)}
    [IsProbabilityMeasure ν] (hl : 0 < ℓ) (ha : Admissible ℓ β τ ν)
    (hd : |l| ≤ ℓ/9) (x : Faces p) :
    ‖perturb ℓ β τ l ν x‖ ≤ 7*(ℓ*dimensionLog p) := by
  have hL : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [perturb,Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul hd (slope_bound hp ha x i
    ⟨(faceDensity_bounds ν hl x i).1,le_rfl⟩) (abs_nonneg _) (by positivity)).trans
  linarith [mul_nonneg hl.le hL]
end SharpV9
