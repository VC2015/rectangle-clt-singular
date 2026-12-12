import SharpV9.Movement

/-! At a solution of the fixed point equation, the linear term cancels
the leading entropy term exactly. The scalar remainder has magnitude
at most the density itself, independently of β and τ. -/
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


def ent (β τ u : ℝ) := ∫ v in (0:ℝ)..u, Real.log (β*(v+τ))
def remainder (τ u : ℝ) := τ * Real.log ((u+τ)/τ) - u

theorem ent_formula {β τ u : ℝ} (hb : 0 < β) (ht : 0 < τ) (hu : 0 ≤ u) :
    ent β τ u - u*Real.log (β*(u+τ)) = remainder τ u := by
  let g := fun v : ℝ => (v+τ)*Real.log (β*(v+τ)) - v
  have hd : ∀ v ∈ uIcc 0 u, HasDerivAt g (Real.log (β*(v+τ))) v := by
    intro v hv
    rw [uIcc_of_le hu] at hv
    have hv0 := hv.1
    have hvp : 0 < v+τ := by positivity
    have hvd := (hasDerivAt_id' v).add_const τ
    have hl := (hvd.const_mul β).log (by positivity)
    convert (hvd.mul hl).sub (hasDerivAt_id' v) using 1
    dsimp
    field_simp
    ring
  have hi : IntervalIntegrable (fun v => Real.log (β*(v+τ))) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.log (by fun_prop)
    intro v hv
    rw [uIcc_of_le hu] at hv
    have hv0 := hv.1
    exact ne_of_gt (by positivity)
  unfold ent
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [g,remainder,zero_add,sub_zero,Real.log_div (by positivity : u+τ ≠ 0) ht.ne',
    Real.log_mul hb.ne' (by positivity : u+τ ≠ 0),Real.log_mul hb.ne' ht.ne']
  ring

theorem remainder_le {τ u : ℝ} (ht : 0 < τ) (hu : 0 ≤ u) : |remainder τ u| ≤ u := by
  have hn : 1 ≤ (u+τ)/τ := (one_le_div ht).mpr (le_add_of_nonneg_left hu)
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le hn)) ht.le
  rw [mul_sub,mul_div_cancel₀ _ ht.ne'] at he
  unfold remainder
  exact abs_le.mpr ⟨by linarith [mul_nonneg ht.le (Real.log_nonneg hn)],by linarith⟩

def correction (ℓ τ l : ℝ) (ν : Measure (Faces p)) (y : Faces p) :=
  l * ∑ i, remainder τ (faceDensity ℓ ν y i)

def pertTest (ℓ β τ l : ℝ) (ν : Measure (Faces p)) (x y : Faces p) :=
  test ℓ ν y + (∑ i, faceDensity ℓ ν y i * (x i - y i)) +
    l * ∑ i, ent β τ (faceDensity ℓ ν y i)

theorem pertTest_eq (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ β τ l : ℝ} (hl : 0 < ℓ) (hb : 0 < β) (ht : 0 < τ)
    {x y : Faces p} (hy : y = x + perturb ℓ β τ l ν y) :
    pertTest ℓ β τ l ν x y = test ℓ ν y + correction ℓ τ l ν y := by
  rw [pertTest,correction,add_assoc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : x i-y i = -(l*Real.log (β*(faceDensity ℓ ν y i+τ))) := by
    have hi := congrFun hy i
    simp only [Pi.add_apply,perturb,logSlope] at hi
    linarith only [hi]
  rw [he,← ent_formula hb ht (faceDensity_bounds ν hl y i).1]
  ring

theorem correction_bound (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (l : ℝ) (y : Faces p) :
    |correction ℓ τ l ν y| ≤ |l| * totalDensity ℓ ν y := by
  rw [correction, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => remainder_le ht (faceDensity_bounds ν hl y i).1

theorem faceDensity_continuous (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (i : Face p) :
    Continuous (fun y => faceDensity ℓ ν y i) := by
  rw [continuous_iff_continuousOn_univ]
  apply continuousOn_of_dominated (bound:= fun _ => 1/ℓ)
  · exact fun y _ => (weight_integrable ν hl y i).aestronglyMeasurable
  · intro y _
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (weight_bounds hl _ _).1]
    exact (weight_bounds hl _ _).2
  · exact integrable_const _
  · exact ae_of_all _ fun z =>
      ((weight_continuous ℓ i).comp (continuous_id.add continuous_const)).continuousOn

theorem correction_continuous (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (l : ℝ) :
    Continuous (correction ℓ τ l ν) := by
  unfold correction
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  have h := faceDensity_continuous ν hl i
  apply Continuous.sub _ h
  apply continuous_const.mul
  apply Continuous.log ((h.add continuous_const).div_const _)
  intro y
  have := (faceDensity_bounds ν hl y i).1
  exact ne_of_gt (by positivity)

end SharpV9
