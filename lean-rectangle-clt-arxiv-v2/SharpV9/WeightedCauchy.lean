import SharpV9.WindowMoments

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

theorem sqrt_cauchy (ρ : Measure ℝ) {f g : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hi : Integrable f ρ) (hj : Integrable g ρ) :
    (∫ x, Real.sqrt (f x*g x) ∂ρ) ≤
      Real.sqrt (∫ x, f x ∂ρ)*Real.sqrt (∫ x, g x ∂ρ) := by
  have hL {u : ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (hk : Integrable u ρ) :
      MemLp (fun x => Real.sqrt (u x)) (ENNReal.ofReal 2) ρ := by
    rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable)]
    simp_rw [Real.sq_sqrt (hu _)]
    exact hk
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun _ => Real.sqrt_nonneg _)) (ae_of_all _ (fun _ => Real.sqrt_nonneg _))
    (hL hf hi) (hL hg hj)
  simp only [Real.rpow_two,Real.sq_sqrt (hf _),Real.sq_sqrt (hg _),←Real.sqrt_eq_rpow] at h
  simp_rw [Real.sqrt_mul (hf _)]
  exact h

/-- The Cauchy–Schwarz step performed under the coordinate law itself. -/
theorem root_mass_window (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : ∀ u w : ℝ, 0 < w → ρ.real (Icc u (u+w)) ≤ K*w)
    {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) :
    (∫ x, Real.sqrt (doubleFace ℓ r x) ∂ρ) ≤
      (256*Real.exp 1)*Real.sqrt (ℓ+r)*((4*Real.log 2)*K) := by
  let a := ℓ+r
  have ha : 0 < a := by unfold a; positivity
  have hk : 0 ≤ K := by simpa using (measureReal_nonneg.trans (h 0 1 zero_lt_one))
  let B := (4*Real.log 2)*K
  have hbk : K ≤ B := le_mul_of_one_le_left hk (by linarith [Real.log_two_gt_d9])
  have hb := hk.trans hbk
  let f := fun x => quadWeight a x * doubleFace ℓ r x
  let g := fun x => (quadWeight a x)⁻¹
  have hf (x) : 0 ≤ f x := mul_nonneg (quadWeight_pos _ _).le (doubleFace_nn hl _ _)
  have hg (x) : 0 ≤ g x := (inv_pos.mpr (quadWeight_pos _ _)).le
  have hi : Integrable g ρ := by
    have hc : Continuous g := (quadWeight_cont a).inv₀ (fun x => (quadWeight_pos a x).ne')
    apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hg x)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hfi,hfe⟩ := quadratic_mass ρ h hl hr
  have he (x) : f x*g x = doubleFace ℓ r x := by
    unfold f g
    rw [mul_comm (quadWeight a x),mul_assoc,mul_inv_cancel₀ (quadWeight_pos _ _).ne',mul_one]
  have hu := sqrt_cauchy ρ hf hg hfi hi
  simp_rw [he] at hu
  apply hu.trans
  apply (mul_le_mul (Real.sqrt_le_sqrt hfe) (Real.sqrt_le_sqrt
    ((inverse_window ρ h ha).trans (mul_le_mul_of_nonneg_left hbk (by positivity : 0 ≤ 4*a))))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  change Real.sqrt (144*Real.exp 2*B)*Real.sqrt (4*a*B) ≤ 256*Real.exp 1*Real.sqrt a*B
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha.le,sq (Real.exp 1),←Real.exp_add]
  norm_num
  linarith only [show 0 ≤ Real.exp 2*a*B^2 by positivity]

theorem coordinate_root (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : WindowBound ρ K) (i : Face p) {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) :
    (∫ y, Real.sqrt (doubleFace ℓ r (y i)) ∂ρ) ≤
      (256*Real.exp 1)*Real.sqrt (ℓ+r)*((4*Real.log 2)*K) := by
  letI : IsProbabilityMeasure (ρ.map (fun y => y i)) :=
    isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  have hv := root_mass_window _ (coordinate_window ρ h i) hl hr
  rw [integral_map (measurable_pi_apply i).aemeasurable
    (double_cont ℓ r hl).sqrt.aestronglyMeasurable] at hv
  exact hv

end SharpV9
