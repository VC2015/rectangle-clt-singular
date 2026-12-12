import SharpV9.ScalarWindow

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

def quadWeight (a x : ℝ) := 1+(x/a)^2

theorem quadWeight_pos (a x : ℝ) : 0 < quadWeight a x := by
  unfold quadWeight; positivity

theorem quadWeight_cont (a : ℝ) : Continuous (quadWeight a) := by
  unfold quadWeight; fun_prop

/-- The interval bound gives the integral of the reciprocal quadratic weight.
We use its superlevel sets, thereby avoiding a choice of density. -/
theorem inverse_window (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {K : ℝ}
    (h : ∀ u w : ℝ, 0 < w → ρ.real (Icc u (u+w)) ≤ K*w) {a : ℝ} (ha : 0 < a) :
    (∫ x, (quadWeight a x)⁻¹ ∂ρ) ≤ 4*a*K := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  let S := fun x : ℝ => Iic ((quadWeight a x)⁻¹)
  let F := fun x t : ℝ => (S x).indicator (1 : ℝ → ℝ) t
  have hme : Measurable (fun x => (quadWeight a x)⁻¹) := (quadWeight_cont a).measurable.inv
  have hi : Integrable (Function.uncurry F) (ρ.prod ν) := by
    let T := {q : ℝ × ℝ | q.2 ≤ (quadWeight a q.1)⁻¹}
    have ht : MeasurableSet T := measurableSet_le measurable_snd (hme.comp measurable_fst)
    exact (integrable_const (μ:=ρ.prod ν) (1:ℝ)).indicator ht
  have hrep (x) : (∫ t, F x t ∂ν) = (quadWeight a x)⁻¹ := by
    have hh : 1 ≤ quadWeight a x := le_add_of_nonneg_right (sq_nonneg _)
    have hu : (quadWeight a x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
    have hp : 0 ≤ (quadWeight a x)⁻¹ := (inv_pos.mpr (quadWeight_pos a x)).le
    have he : S x ∩ Ioc 0 1 = Ioc 0 ((quadWeight a x)⁻¹) := by
      ext t
      exact ⟨fun ht => ⟨ht.2.1,ht.1⟩,fun ht => ⟨ht.2,ht.1,ht.2.trans hu⟩⟩
    unfold F
    rw [integral_indicator_one (show MeasurableSet (S x) from measurableSet_Iic)]
    unfold ν Measure.real
    rw [Measure.restrict_apply (show MeasurableSet (S x) from measurableSet_Iic),he]
    change volume.real _ = _
    rw [Real.volume_real_Ioc,sub_zero,max_eq_left hp]
  have hf : IntervalIntegrable (fun t : ℝ => t^(-(1/2:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hfi : Integrable (fun t : ℝ => t^(-(1/2:ℝ))) ν := hf.1
  have hval : (∫ t, t^(-(1/2:ℝ)) ∂ν) = 2 := by
    unfold ν
    rw [←intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
    norm_num
  simp_rw [←hrep]
  rw [integral_integral_swap hi]
  apply le_trans _ (show (∫ t, (2*a*K)*t^(-(1/2:ℝ)) ∂ν) ≤ 4*a*K by
    rw [integral_const_mul,hval]; exact le_of_eq (by ring))
  refine integral_mono_ae hi.integral_prod_right (hfi.const_mul _) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  let T := {x | t ≤ (quadWeight a x)⁻¹}
  have ht' : 0 < t := ht.1
  have hT : MeasurableSet T := measurableSet_le measurable_const hme
  let b := a/Real.sqrt t
  have hb : 0 < b := by unfold b; positivity
  have hsub : T ⊆ Icc (-b) (-b+2*b) := by
    intro x hx
    have he := (le_inv_comm₀ ht' (quadWeight_pos a x)).mp hx
    have hw : (x/a)^2 ≤ t⁻¹ := (le_add_of_nonneg_left zero_le_one).trans he
    have hi' : |x| ≤ b := by
      apply le_of_sq_le_sq _ hb.le
      rw [sq_abs,show b = a/Real.sqrt t from rfl,div_pow,Real.sq_sqrt ht'.le]
      rw [div_pow, div_le_iff₀ (by positivity)] at hw
      rwa [div_eq_inv_mul]
    rw [show -b+2*b=b by ring]
    exact abs_le.mp hi'
  change (∫ x, T.indicator (1 : ℝ → ℝ) x ∂ρ) ≤ _
  rw [integral_indicator_one hT]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (h (-b) (2*b) (by positivity)).trans_eq
  unfold b
  rw [Real.rpow_neg ht'.le,←Real.sqrt_eq_rpow]
  ring

end SharpV9
