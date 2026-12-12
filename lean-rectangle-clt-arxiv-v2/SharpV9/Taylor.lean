import SharpV9.Center

/-! A scalar Taylor estimate with an arbitrary common Hessian. Only
a uniform error bound for the second derivative on the segment is
needed. Two applications of the mean value inequality avoid integrating
a family of random Taylor remainders. -/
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


theorem line_error {F G H : ℝ → ℝ} {a b L : ℝ} (ha : 0 ≤ a)
    (hF : ∀ r, HasDerivAt F (G r) r) (hG : ∀ r, HasDerivAt G (H r) r)
    (hh : ∀ r ∈ Icc 0 a, |H r-L| ≤ b) :
    |G a-G 0-a*L| ≤ b*a ∧ |F a-F 0-a*G 0-a^2/2*L| ≤ b*a^2 := by
  let g := fun r => G r-G 0-r*L
  let f := fun r => F r-F 0-r*G 0-r^2/2*L
  have hg (r : ℝ) : HasDerivAt g (H r-L) r := by
    simpa only [one_mul] using (((hG r).sub_const (G 0)).sub ((hasDerivAt_id' r).mul_const L))
  have hf (r : ℝ) : HasDerivAt f (g r) r := by
    convert ((((hF r).sub_const (F 0)).sub ((hasDerivAt_id' r).mul_const (G 0))).sub
      ((((hasDerivAt_id' r).pow 2).div_const 2).mul_const L)) using 1
    unfold g
    ring
  have he (r) (hr : r ∈ Icc (0:ℝ) a) : ‖g r‖ ≤ b*r := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=g) (f':=fun r => H r-L) (a:=0) (b:=a) (C:=b)
      (fun x _ => (hg x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs];exact hh x ⟨hx.1,hx.2.le⟩) r hr
    simpa only [show g 0 = 0 by simp [g],sub_zero] using h
  have hb : 0 ≤ b := (abs_nonneg _).trans (hh 0 ⟨le_rfl,ha⟩)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (f':=g)
    (a:=0) (b:=a) (C:=b*a) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => (he x ⟨hx.1,hx.2.le⟩).trans (mul_le_mul_of_nonneg_left hx.2.le hb))
    a ⟨ha,le_rfl⟩
  rw [show f 0 = 0 by simp [f],sub_zero,sub_zero,mul_assoc,←sq] at h
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact ⟨he a ⟨ha,le_rfl⟩,h⟩

theorem calibrated_error {t b L : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    {F G H : ℝ → ℝ} (hF : ∀ r, HasDerivAt F (G r) r)
    (hG : ∀ r, HasDerivAt G (H r) r)
    (hh : ∀ r ∈ Icc 0 (thinningScale t), |H r-L| ≤ b) :
    let a := thinningScale t
    |(t-3)/(1+t)^3 * (F a - F 0 - a*G 0) +
      thinningProbability t * (G a - G 0) + L/2| ≤ 4*b := by
  let a := thinningScale t
  let c := (t-3)/(1+t)^3
  let q := thinningProbability t
  have hp : 0 < 1+t := by linarith [ht.1]
  have ha : 0 < a := hp
  have hb : 0 ≤ b := (abs_nonneg _).trans (hh 0 ⟨le_rfl,ha.le⟩)
  have hq : |q| * a ≤ 1 := by
    rw [abs_of_nonneg (thinningProbability_nonneg (show t ≤ 1 by linarith [ht.2]))]
    unfold thinningProbability a thinningScale
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_nonneg ht.1 hp.le]
  have hc : |c| * a^2 ≤ 3 := by
    unfold c a thinningScale
    rw [abs_div,abs_of_pos (pow_pos hp 3),abs_of_nonpos (by linarith [ht.2] : t-3 ≤ 0)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_nonneg ht.1 (sq_nonneg (1+t))]
  have he : c*a^2/2+q*a = -(1/2) := by
    unfold c a q thinningProbability thinningScale
    field_simp
    ring
  obtain ⟨h1,h2⟩ := line_error ha.le hF hG hh
  have heq : c * (F a-F 0-a*G 0) + q * (G a-G 0) + L/2 =
      c*(F a-F 0-a*G 0-a^2/2*L) + q*(G a-G 0-a*L) := by
    linarith only [congrArg (fun u => u * L) he]
  change |c * (F a-F 0-a*G 0) + q * (G a-G 0) + L/2| ≤ 4*b
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg q))).trans
  linarith only [mul_le_mul_of_nonneg_right hc hb,mul_le_mul_of_nonneg_right hq hb]

end SharpV9
