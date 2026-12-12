import SharpV9.Continuity
import SharpV9.KernelCalc

/-! Identify the gradient of the smoothed test and the Hessian applied
to a direction. Uniform domination works for every noise law. -/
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

open Filter Topology

def scoreLine (x v : Faces p) (t : ℝ) := x + t • v

theorem scoreLine_deriv (x v z : Faces p) (t : ℝ) (i : Face p) :
    HasDerivAt (fun u => (scoreLine x v u + z) i) (v i) t := by
  simpa only [scoreLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
    ((((hasDerivAt_id' t).mul_const (v i)).const_add (x i)).add_const (z i))

def baseAction (ℓ : ℝ) (x v : Faces p) := ∑ i, weight ℓ x i * v i

theorem baseAction_continuous (ℓ : ℝ) (v : Faces p) :
    Continuous (fun x => baseAction ℓ x v) := by
  unfold baseAction
  exact continuous_finset_sum _ fun i _ => (weight_continuous ℓ i).mul continuous_const

theorem baseAction_norm {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) :
    ‖baseAction ℓ x v‖ ≤ (1/ℓ)*‖v‖ := by
  unfold baseAction
  rw [Real.norm_eq_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i, weight ℓ x i * ‖v‖)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_pos (weight_bounds hl _ _).1,←Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (weight_bounds hl _ _).1.le
  rw [←Finset.sum_mul,weight_sum]
  exact mul_le_mul_of_nonneg_right (rate_bounds hl x).2 (norm_nonneg _)

theorem weightAction_continuous (ℓ : ℝ) (v : Faces p) (i : Face p) :
    Continuous (fun x => weightAction ℓ x v i) := by
  have hm : Continuous (fun x => meanShift ℓ x v) := by
    unfold meanShift share
    apply continuous_finset_sum
    intro j _
    have h := logistic_continuous (p:=p) ℓ
    fun_prop
  unfold weightAction
  exact ((weight_continuous ℓ i).mul
    (continuous_const.sub (continuous_const.mul hm))).div_const _

theorem weightAction_norm {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) (i : Face p) :
    ‖weightAction ℓ x v i‖ ≤ 1/ℓ*(3*‖v‖/ℓ) := by
  rw [Real.norm_eq_abs]
  exact (weightAction_bound hl x v i).trans
    (mul_le_mul_of_nonneg_right (weight_bounds hl _ _).2 (by positivity))

theorem integrated_line (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    (x v : Faces p) (t : ℝ) {g d : Faces p → ℝ} {M N : ℝ}
    (hg : Continuous g) (hd : Continuous d)
    (hgn : ∀ y, ‖g y‖ ≤ M) (hdn : ∀ y, ‖d y‖ ≤ N)
    (h : ∀ z u, HasDerivAt (fun s => g (scoreLine x v s + z))
      (d (scoreLine x v u + z)) u) :
    HasDerivAt (fun u => ∫ z, g (scoreLine x v u + z) ∂ν)
      (∫ z, d (scoreLine x v t + z) ∂ν) t := by
  have hm (u) : AEStronglyMeasurable (fun z => g (scoreLine x v u + z)) ν :=
    (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hi : Integrable (fun z => g (scoreLine x v t + z)) ν :=
    (integrable_const M).mono' (hm t) (ae_of_all _ fun _ => hgn _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u z => g (scoreLine x v u + z)) (F':=fun u z => d (scoreLine x v u + z))
    (x₀:=t) (bound:=fun _ => N) zero_lt_one (Eventually.of_forall hm) hi
    (hd.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ => hdn _) (integrable_const N) (ae_of_all _ fun z u _ => h z u)).2

theorem test_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) (t : ℝ) :
    HasDerivAt (fun u => test ℓ ν (scoreLine x v u))
      (∑ i, faceDensity ℓ ν (scoreLine x v t) i * v i) t := by
  have h := integrated_line ν x v t (g:=fun y => -logistic ℓ y) (d:=fun y => baseAction ℓ y v)
    (logistic_continuous ℓ).neg (baseAction_continuous ℓ v)
    (M:=1) (fun y => by rw [norm_neg,Real.norm_eq_abs,abs_of_pos (logistic_bounds _ _).1]
                        exact (logistic_bounds _ _).2)
    (fun y => baseAction_norm hl y v)
    (fun z u => by simpa only [baseAction,neg_neg] using
      (logistic_deriv (x:=fun s => scoreLine x v s + z) (scoreLine_deriv x v z u) ℓ).neg)
  have he : (∫ z, baseAction ℓ (scoreLine x v t + z) v ∂ν) =
      ∑ i, faceDensity ℓ ν (scoreLine x v t) i * v i := by
    unfold baseAction faceDensity
    rw [integral_finset_sum _ (fun i _ => (weight_integrable ν hl (scoreLine x v t) i).mul_const (v i))]
    simp only [integral_mul_const]
  rw [he] at h
  simpa only [test,integral_neg] using h

def hessianAction (ℓ : ℝ) (ν : Measure (Faces p)) (x v : Faces p) (i : Face p) :=
  ∫ z, weightAction ℓ (x+z) v i ∂ν

theorem density_deriv (ν : Measure (Faces p)) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hl : 0 < ℓ) (x v : Faces p) (t : ℝ) (i : Face p) :
    HasDerivAt (fun u => faceDensity ℓ ν (scoreLine x v u) i)
      (hessianAction ℓ ν (scoreLine x v t) v i) t := by
  exact integrated_line ν x v t (g:=fun y => weight ℓ y i) (d:=fun y => weightAction ℓ y v i)
    (weight_continuous ℓ i) (weightAction_continuous ℓ v i)
    (M:=1/ℓ) (fun y => by rw [Real.norm_eq_abs,abs_of_pos (weight_bounds hl y i).1]
                          exact (weight_bounds hl y i).2)
    (fun y => weightAction_norm hl y v i)
    (fun z u => weight_deriv (x:=fun s => scoreLine x v s + z)
      (scoreLine_deriv x v z u) ℓ i)

end SharpV9
