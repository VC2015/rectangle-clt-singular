import SharpV9.TiltCutoff

/-! Dilate a fixed smooth cutoff. Its derivative costs one inverse radius, and the integrated edge error therefore costs two. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped Topology
open Filter

def fixedBump (p : ℕ) : ContDiffBump (0 : Vector p) := ⟨1,2,by norm_num,by norm_num⟩
def fixedCut (p : ℕ) : TestCore p :=
  ⟨fixedBump p,(fixedBump p).contDiff,(fixedBump p).hasCompactSupport⟩

def shrink (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem shrink_pos (n : ℕ) : 0 < shrink n := by unfold shrink; positivity

def bigCut (p n : ℕ) : TestCore p :=
  ⟨fun g => (fixedCut p).val (shrink n • g),
    (fixedCut p).property.1.comp (contDiff_id.const_smul (shrink n)),
    (fixedCut p).property.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (shrink_pos n).ne')⟩

theorem bigCut_pd (j : Fin p) (n : ℕ) (g : Vector p) :
    pd j (bigCut p n).val g = pd j (fixedCut p).val (shrink n • g) * shrink n := by
  have hl : HasDerivAt (fun s => (fixedCut p).val (unitLine (shrink n • g) j s))
      (pd j (fixedCut p).val (shrink n • g)) (0*shrink n) := by
    rw [zero_mul]
    exact pd_line (fixedCut p).property.1 _ _
  have hd := hl.comp (h:=fun s => s*shrink n) 0 ((hasDerivAt_id' (0:ℝ)).mul_const (shrink n))
  have eq (s : ℝ) : unitLine (shrink n • g) j (s*shrink n) = shrink n • unitLine g j s := by
    rw [unitLine,unitLine,smul_add,mul_comm s,MulAction.mul_smul]
  simp only [Function.comp_def,eq,one_mul] at hd
  exact (pd_line (bigCut p n).property.1 g j).unique hd

theorem cut_covers (f : TestCore p) :
    ∀ᶠ n in atTop, ∀ g, f.val g * (bigCut p n).val g = f.val g := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport f.val) from f.property.2).isBounded.subset_closedBall 0
  have ht : Tendsto shrink atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(ht.mul_const R).eventually (gt_mem_nhds (by norm_num : 0 * R < (1:ℝ)))] with n hn
  intro g
  by_cases hg : f.val g = 0
  · simp [hg]
  have hb := hR (subset_closure (show g ∈ Function.support f.val from hg))
  rw [Metric.mem_closedBall,dist_zero_right] at hb
  have he : (bigCut p n).val g = 1 := by
    apply (fixedBump p).one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (shrink_pos n).le]
    exact (mul_le_mul_of_nonneg_left hb (shrink_pos n).le).trans (le_of_lt hn)
  rw [he,mul_one]

theorem cut_grad_bound (p : ℕ) : ∃ C : ℝ, ∀ n (g : Vector p),
    ∑ j, (pd j (bigCut p n).val g)^2 ≤ C * (shrink n)^2 := by
  choose B hB using fun j => compact_bound (compact_pd (fixedCut p) j)
  refine ⟨∑ j, (B j)^2,fun n g => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [bigCut_pd,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hB j _).trans (le_abs_self _))) (sq_nonneg _)

variable (m : TiltModel p) {u : Vector p → ℝ}

theorem cut_edge_limit (hu : MemLp u 2 m.μ) :
    Tendsto (fun n => ∫ g, m.edgeEnergy (bigCut p n) u g) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := cut_grad_bound p
  have hi := (model_integrable_iff m _).mp ((memLp_two_iff_integrable_sq hu.1).mp hu)
  have ht : Tendsto shrink atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let M := ∫ g, m.w g * (u g)^2
  have hx : Tendsto (fun n => M * (C * (shrink n)^2)) atTop (𝓝 0) := by
    simpa using (((ht.pow 2).const_mul C).const_mul M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx ?_ ?_
  · intro n
    exact integral_nonneg fun g => Finset.sum_nonneg fun j _ =>
      mul_nonneg (model_w_pos m g).le (sq_nonneg _)
  intro n
  dsimp only [M]
  rw [←integral_mul_const]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun g => Finset.sum_nonneg fun j _ => mul_nonneg (model_w_pos m g).le (sq_nonneg _)
  · exact hi.mul_const _
  refine ae_of_all _ fun g => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC n g) (mul_nonneg (model_w_pos m g).le (sq_nonneg (u g))))
  unfold TiltModel.edgeEnergy
  simp only [Finset.mul_sum,mul_pow,mul_assoc]
  exact le_rfl

end SharpV9
