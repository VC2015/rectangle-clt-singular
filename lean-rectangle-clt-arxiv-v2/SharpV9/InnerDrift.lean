import SharpV9.GroupDrift

/-! Evaluate the inner term of the product-law identity with the law of
the displaced scores. The resulting bound applies to either group. -/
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


theorem sliced_measurable {F : Vector p → Vector p → ℝ → ℝ}
    (hc : Continuous (fun r : Vector p × Vector p × ℝ => F r.1 r.2.1 r.2.2))
    (x : Vector p) : Measurable (fun q : Vector p × ℝ => F x (x+q.1) q.2) := by
  have hh : Continuous (fun r : Vector p × ℝ => (x,x+r.1,r.2)) := by fun_prop
  exact (hc.comp hh).measurable

theorem drift_displaced (ν : Measure (Vector p)) [IsProbabilityMeasure ν]
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (x : Vector p) :
    (∫ z, driftShift s A hb ht hd t x (x+z) ∂ν) =
      ∫ y, driftDot (signs x) (totalGradient s.bandwidth (noise A t) y)
        ∂displacedAt ν s A t β τ l hb ht hd x := by
  have hi : Integrable (fun q => driftScalar s A hb ht hd t x (x+q.1) q.2)
      (ν.prod unitShift) := by
    have hm := sliced_measurable (F:=driftScalar s A hb ht hd t)
      (driftScalar_continuous s A hb ht hd t) x
    exact (integrable_const _).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun r => driftScalar_bound s A hb ht hd t x (x+r.1) r.2)
  have hc := freeze_time (fun u => totalGradient s.bandwidth (noise A u))
    (totalGradient_continuous A s.bandwidth_pos) t
  have hm : Continuous (fun y => driftDot (signs x) (totalGradient s.bandwidth (noise A t) y)) :=
    driftDot_cont.comp (continuous_const.prodMk hc)
  rw [displacedAt,displacedLaw,integral_map (displaced_measurable s _ _ x).aemeasurable
    hm.aestronglyMeasurable]
  exact (integral_prod _ hi).symm

theorem group_inner_bound (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    {g : Fin n → Bool} (hg : Balanced μ ξ g) (b : Bool)
    (s : FaceSmoother p) (hδ : δ ≤ s.bandwidth)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Ioc (0:ℝ) (1/2)) (ha : Admissible s.bandwidth β τ (noise A t))
    (x : Vector p) {U W : ℝ} (hW : 0 ≤ W)
    (hv : ∀ i j, |signs x i + signs x j| ≤ U * Real.sqrt (1+corr A i j) + W) :
    let ρ := displacedAt (groupLaw μ ξ t g (!b)) s A t β τ l hb ht hd x
    let C := (4*Real.log 2)*densityFactor μ ξ A
    |∫ z, driftShift s A hb ht hd t x (x+z) ∂groupLaw μ ξ t g (!b)| ≤
      C*(‖signs x‖ * (2*Real.sqrt (dimensionLog p))) / Real.sqrt t +
      (U*(∫ y, smoothRidge A s.bandwidth t y ∂ρ) + W*(C*(3/s.bandwidth))) := by
  intro ρ C
  have htm : t ∈ Icc (0:ℝ) (1/2) := ⟨hm.1.le,hm.2⟩
  letI := group_probability h g (!b) htm
  letI : IsProbabilityMeasure ρ := by unfold ρ displacedAt; infer_instance
  have hw : s.bandwidth ≤ shiftWidth s :=
    le_mul_of_one_le_right s.bandwidth_pos.le (log_exp_mul_nat_ge_one hp)
  have hK : 0 ≤ densityFactor μ ξ A := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    unfold densityFactor shellFactor
    positivity
  have hw' : WindowBound ρ (densityFactor μ ξ A) := by
    have hh := group_window h hp hg b htm A s
      (perturb_lipschitz (noise A t) s.bandwidth_pos hb ht hd)
      (s.bandwidth_pos.trans_le hw) (hδ.trans hw) (by norm_num : (0:ℝ) ≤ 7)
      (perturb_bound hp s.bandwidth_pos ha hd) x
    norm_num at hh
    exact hh
  rw [drift_displaced _ s A hb ht hd t x]
  apply abs_integral_le_integral_abs.trans
  exact fixed_drift_bound ρ hw' hK hp A (by rw [hA]; exact hu) (signed_unit hu A hA)
    hm.1 s.bandwidth_pos (signs x) hW hv
end SharpV9
