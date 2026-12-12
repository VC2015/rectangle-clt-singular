import SharpV9.ScalarWindow

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

theorem broad_pdf {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) (x : ℝ) :
    (ℓ+r)*(∫ z, oneFace (2*ℓ) (x+r*z) ∂gaussianReal 0 4) ≤ 8 := by
  have h2 : 0 < 2*ℓ := by positivity
  have h0 := integral_mono_of_nonneg (μ:=gaussianReal 0 4)
    (ae_of_all _ fun z => (oneFace_bounds h2 (x+r*z)).1)
    (integrable_const (1/(2*ℓ))) (ae_of_all _ fun z => (oneFace_bounds h2 (x+r*z)).2)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at h0
  rw [add_mul]
  have hh := (le_div_iff₀' h2).mp h0
  rcases hr.eq_or_lt with he|h
  · subst r
    rw [zero_mul]
    linarith
  have hm : Measurable (fun z : ℝ => r*z) := measurable_const.mul measurable_id
  letI : IsProbabilityMeasure ((gaussianReal 0 4).map (fun z => r*z)) :=
    isProbabilityMeasure_map hm.aemeasurable
  have hb := oneFace_average _ (normal_four_window h) h2 x
  have hc : Continuous (fun z => oneFace (2*ℓ) (x+z)) :=
    (oneFace_cont _).comp (continuous_const.add continuous_id)
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,←mul_div_assoc,mul_one,
      le_div_iff₀' h] at hb
  linarith only [hh,hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem sqrt_double_bound {ℓ r : ℝ} (hl : 0 < ℓ) (hr : 0 ≤ r) (x : ℝ) :
    Real.sqrt (doubleFace ℓ r x) ≤
      256*Real.exp 1*Real.sqrt (ℓ+r)*oneFace (4*(ℓ+r)) x := by
  let a := ℓ+r
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 ≤ doubleFace ℓ r x := doubleFace_nn hl r x
  have he : Real.exp (|x|/(2*a))*(a*doubleFace ℓ r x) ≤ 128*Real.exp 2 := by
    rw [mul_left_comm]
    have h := mul_le_mul_of_nonneg_left (doubleFace_decay hl hr x) ha.le
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left (broad_pdf hl hr x) (by positivity : 0 ≤ 16*Real.exp 2)
    unfold a
    linarith only [hh]
  have hf : Real.sqrt a * Real.sqrt (doubleFace ℓ r x) ≤
      16*Real.exp 1*Real.exp (-|x|/(4*a)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hd,mul_pow,mul_pow,
        ←Real.exp_nat_mul,←Real.exp_nat_mul]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (|x|/(2*a)))
    apply he.trans
    rw [mul_comm (Real.exp _),mul_assoc,←Real.exp_add,
      show (↑(2:ℕ):ℝ)*(-|x|/(4*a))+|x|/(2*a) = 0 by push_cast; ring, Real.exp_zero]
    norm_num
    linarith [Real.exp_pos 2]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr ha)
  apply hf.trans
  apply (mul_le_mul_of_nonneg_left (oneFace_exp (by positivity : 0 < 4*a) x).2
    (by positivity : 0 ≤ 16*Real.exp 1)).trans
  change _ ≤ Real.sqrt a * (256*Real.exp 1*Real.sqrt a*oneFace (4*a) x)
  exact le_of_eq (by ring_nf; rw [Real.sq_sqrt ha.le]; ring)

theorem coordinate_rate (ρ : Measure (Faces p)) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : WindowBound ρ K) (i : Face p) {a : ℝ} (ha : 0 < a) :
    (∫ y, oneFace a (y i) ∂ρ) ≤ (4*Real.log 2)*K := by
  letI : IsProbabilityMeasure (ρ.map (fun y => y i)) :=
    isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  have hh := oneFace_average _ (coordinate_window ρ h i) ha 0
  simp only [zero_add] at hh
  rw [integral_map (measurable_pi_apply i).aemeasurable (oneFace_cont _).aestronglyMeasurable] at hh
  exact hh

end SharpV9
