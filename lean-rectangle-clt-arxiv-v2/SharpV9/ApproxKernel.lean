import SharpV9.MovingBound

/-! The normalized bumps preserve Lebesgue integrals. A quadratic majorant on a slightly larger ball controls each smoothed function on the original compact set. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped Topology Convolution
open Filter

def smallBump (p n : ℕ) : ContDiffBump (0 : Vector p) :=
  ⟨shrink n/2,shrink n,half_pos (shrink_pos n),half_lt_self (shrink_pos n)⟩
def kernelTest (p n : ℕ) : TestCore p :=
  ⟨(smallBump p n).normed volume,(smallBump p n).contDiff_normed,
    (smallBump p n).hasCompactSupport_normed⟩
def avg (a : Vector p → ℝ) (n : ℕ) := moll a (kernelTest p n)

theorem avg_ae {a : Vector p → ℝ} (ha : LocallyIntegrable a volume) :
    ∀ᵐ g ∂volume, Tendsto (fun n => avg a n g) atTop (𝓝 (a g)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=smallBump p) (K:=2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => show shrink n ≤ 2*(shrink n/2) by linarith) ha
  filter_upwards [h] with g hg
  refine hg.congr fun n => ?_
  rw [←convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]
  unfold avg moll
  simp only [convolution_def,ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,kernelTest,mul_comm]

theorem kernel_int (p n : ℕ) : Integrable (kernelTest p n).val volume :=
  compact_vol ⟨(kernelTest p n).property.1.continuous,(kernelTest p n).property.2⟩

theorem avg_int {a : Vector p → ℝ} (ha : Integrable a volume) (n : ℕ) :
    Integrable (avg a n) volume :=
  ha.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (kernel_int p n)

theorem avg_total {a : Vector p → ℝ} (ha : Integrable a volume) (n : ℕ) :
    (∫ g, avg a n g) = ∫ g, a g := by
  unfold avg moll
  rw [integral_convolution _ ha (kernel_int p n)]
  change (∫ g, a g) * (∫ g, (smallBump p n).normed volume g) = _
  rw [ContDiffBump.integral_normed,mul_one]

theorem avg_nonneg {a : Vector p → ℝ} (ha : ∀ g, 0 ≤ a g) (n : ℕ) (z : Vector p) :
    0 ≤ avg a n z := by
  change 0 ≤ ∫ g, a g * (smallBump p n).normed volume (z-g)
  exact integral_nonneg fun g => mul_nonneg (ha g) ((smallBump p n).nonneg_normed _)

def LocalControl (G F : ℕ → Vector p → ℝ) : Prop :=
  ∀ K : Set (Vector p), IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, ∀ z ∈ K, (F n z)^2 ≤ C * G n z

theorem avg_control {a b : Vector p → ℝ} (ha : LocallyIntegrable a volume)
    (hb : Integrable b volume) {c : Vector p → ℝ} (hc : Continuous c)
    (he : ∀ g, (a g)^2 = c g * b g) (hp : ∀ g, 0 ≤ b g) :
    LocalControl (avg b) (avg a) := by
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Vector p) (R+1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro n z hz
  let k := fun g => (kernelTest p n).val (z-g)
  let t := avg a n z
  have ik : Integrable k volume := (kernel_int p n).comp_sub_left z
  have hk : (∫ g, k g) = 1 := by
    unfold k
    rw [integral_sub_left_eq_self]
    exact (smallBump p n).integral_normed
  have ia := moll_int ha (kernelTest p n) z
  have ib := moll_int hb.locallyIntegrable (kernelTest p n) z
  have hm : (∫ g, 2*t * (a g * k g)) ≤
      ∫ g, |C| * (b g * k g) + t^2 * k g := by
    apply integral_mono (ia.const_mul _) ((ib.const_mul _).add (ik.const_mul _))
    intro g
    change 2*t * (a g * k g) ≤ |C| * (b g * k g) + t^2 * k g
    by_cases h0 : k g = 0
    · simp [h0]
    have ht : z-g ∈ Function.support ((smallBump p n).normed volume) := h0
    rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at ht
    have hl : ‖z-g‖ ≤ 1 := ht.le.trans (show shrink n ≤ 1 by
      unfold shrink; exact div_le_self (by norm_num) (by simp))
    have hz' := hR hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz'
    have hg : g ∈ Metric.closedBall (0 : Vector p) (R+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      calc
        _ = ‖z-(z-g)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hz' hl)
    have hc' := hC g hg
    rw [Real.norm_eq_abs] at hc'
    have hb' : (a g)^2 ≤ |C| * b g := by
      rw [he]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hc'.trans (le_abs_self _))) (hp g)
    have hq : 2*t*a g ≤ |C| * b g + t^2 := by nlinarith only [sq_nonneg (t-a g),hb']
    have hn : 0 ≤ k g := (smallBump p n).nonneg_normed _
    linarith only [mul_le_mul_of_nonneg_right hq hn]
  rw [integral_add (ib.const_mul _) (ik.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hk] at hm
  change 2*t*t ≤ |C| * avg b n z + t^2*1 at hm
  change t^2 ≤ _
  linarith

end SharpV9
