import SharpV9.ApproxKernel

/-! Local quadratic control is stable under multiplication by a continuous coefficient and under subtraction. This suffices for the drift commutator and the cutoff and dual pairings. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open Filter
open scoped Topology
variable {F H G : ℕ → Vector p → ℝ} {a c f : Vector p → ℝ}

theorem control_mul (h : LocalControl G F) (hc : Continuous c) :
    LocalControl G (fun n g => F n g * c g) := by
  intro K hK
  obtain ⟨C,hC,hb⟩ := h K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C*B^2,mul_nonneg hC (sq_nonneg _),fun n g hg => ?_⟩
  have hi := hB g hg
  rw [Real.norm_eq_abs] at hi
  rw [mul_pow,mul_right_comm C]
  exact mul_le_mul (hb n g hg) (sq_le_sq.mpr (hi.trans (le_abs_self _))) (sq_nonneg _)
    ((sq_nonneg _).trans (hb n g hg))

theorem control_sub (h : LocalControl G F) (hh : LocalControl G H) :
    LocalControl G (fun n g => F n g - H n g) := by
  intro K hK
  obtain ⟨C,hC,hb⟩ := h K hK
  obtain ⟨B,hB,ha⟩ := hh K hK
  refine ⟨2*(C+B),by positivity,fun n g hg => ?_⟩
  change (F n g - H n g)^2 ≤ _
  nlinarith only [hb n g hg,ha n g hg,sq_nonneg (F n g + H n g)]

theorem compact_control {a : Vector p → ℝ} (hp : ∀ g, 0 ≤ a g)
    (hc : CompactFn c) (h : LocalControl (avg a) F) :
    ∃ D : ℝ, ∀ n g, |c g * (F n g)^2| ≤ D * avg a n g := by
  obtain ⟨C,hC,he⟩ := h (tsupport c) hc.supp
  obtain ⟨B,hB⟩ := compact_bound hc
  refine ⟨|B| * C,fun n g => ?_⟩
  have hg := avg_nonneg hp n g
  by_cases h0 : c g = 0
  · rw [h0,zero_mul,abs_zero]; positivity
  rw [abs_mul,abs_of_nonneg (sq_nonneg (F n g)),mul_assoc]
  exact mul_le_mul ((hB g).trans (le_abs_self _))
    (he n g (subset_closure h0)) (sq_nonneg _) (abs_nonneg _)

theorem square_limit (ha : Integrable a volume) (hp : ∀ g, 0 ≤ a g)
    (hc : CompactFn c) (h : LocalControl (avg a) F) (hF : ∀ n, Continuous (F n))
    (ht : ∀ᵐ g ∂volume, Tendsto (fun n => F n g) atTop (𝓝 (f g))) :
    Tendsto (fun n => ∫ g, c g * (F n g)^2) atTop (𝓝 (∫ g, c g * (f g)^2)) := by
  obtain ⟨D,hD⟩ := compact_control hp hc h
  apply moving_bound (G:=fun n g => D * avg a n g) (g:=fun g => D * a g)
    (fun n => compact_vol (compact_mul hc ((hF n).pow 2)))
    (fun n => (avg_int ha n).const_mul D) (ha.const_mul D) _ hD
  · filter_upwards [ht] with g hg using (hg.pow 2).const_mul _
  · filter_upwards [avg_ae ha.locallyIntegrable] with g hg using hg.const_mul _
  · intro n
    rw [integral_const_mul,avg_total ha,integral_const_mul]

theorem linear_limit (ha : Integrable a volume) (hp : ∀ g, 0 ≤ a g)
    (hc : CompactFn c) (h : LocalControl (avg a) F) (hF : ∀ n, Continuous (F n))
    (ht : ∀ᵐ g ∂volume, Tendsto (fun n => F n g) atTop (𝓝 (f g))) :
    Tendsto (fun n => ∫ g, c g * F n g) atTop (𝓝 (∫ g, c g * f g)) := by
  obtain ⟨D,hD⟩ := compact_control hp hc h
  have ic := (compact_vol hc).abs
  refine moving_bound (G:=fun n g => |c g| + D * avg a n g) (g:=fun g => |c g| + D * a g)
    (fun n => compact_vol (compact_mul hc (hF n)))
    (fun n => ic.add ((avg_int ha n).const_mul D)) (ic.add (ha.const_mul D)) ?_ ?_ ?_ ?_
  · intro n
    rw [integral_add ic ((avg_int ha n).const_mul D),integral_add ic (ha.const_mul D),
      integral_const_mul,avg_total ha,integral_const_mul]
  · intro n g
    have hi := hD n g
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F n g))] at hi
    rw [abs_mul]
    have he : |F n g| ≤ 1 + (F n g)^2 := by
      nlinarith [sq_abs (F n g),sq_nonneg (|F n g|-1)]
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg (c g))).trans (by
      rw [mul_add,mul_one]; exact add_le_add_left hi _)
  · filter_upwards [ht] with g hg using hg.const_mul _
  · filter_upwards [avg_ae ha.locallyIntegrable] with g hg using (hg.const_mul D).const_add _

end SharpV9
