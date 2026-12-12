import SharpV9.WeakLimit

/-! The mollified second moment provides a moving majorant. Its integral is preserved, so the positive excess over the change of majorant admits an ordinary dominated convergence proof. -/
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

theorem moving_bound {F G : ℕ → Vector p → ℝ} {f g : Vector p → ℝ}
    (hF : ∀ n, Integrable (F n) volume) (hG : ∀ n, Integrable (G n) volume)
    (hg : Integrable g volume) (he : ∀ n, (∫ x, G n x) = ∫ x, g x)
    (hb : ∀ n x, |F n x| ≤ G n x)
    (h1 : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (h2 : ∀ᵐ x ∂volume, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, f x)) := by
  have hfg : ∀ᵐ x ∂volume, |f x| ≤ g x := by
    filter_upwards [h1,h2] with x hx hy
    exact le_of_tendsto_of_tendsto' hx.abs hy (fun n => hb n x)
  have hf : Integrable f volume := hg.mono'
    (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hF n).1) h1) (by simpa using hfg)
  let Z := fun n x => |F n x - f x| - (G n x - g x)
  let H := fun n x => (Z n x + |Z n x|)
  have hi (n) : Integrable (H n) volume := by
    have hz : Integrable (Z n) volume := ((hF n).sub hf).abs.sub ((hG n).sub hg)
    exact hz.add hz.abs
  have ht : Tendsto (fun n => ∫ x, H n x) atTop (𝓝 (∫ _ : Vector p, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4*g x) (fun n => (hi n).1)
      (hg.const_mul 4) ?_ ?_
    · intro n
      filter_upwards [hfg] with x hx
      have h0 := (abs_nonneg _).trans hx
      have hz : Z n x ≤ 2*g x := by
        unfold Z
        linarith [abs_sub (F n x) (f x), hb n x]
      rw [Real.norm_eq_abs]
      unfold H
      apply abs_le.mpr
      rcases le_total 0 (Z n x) with h|h
      · rw [abs_of_nonneg h]; constructor <;> linarith
      · rw [abs_of_nonpos h]; constructor <;> linarith
    · filter_upwards [h1,h2] with x hx hy
      have ht := (hx.sub (tendsto_const_nhds (x:=f x))).abs.sub (hy.sub (tendsto_const_nhds (x:=g x)))
      simpa [H,Z] using (ht.add ht.abs)
  rw [integral_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [Real.dist_eq,←integral_sub (hF n) hf]
  refine abs_integral_le_integral_abs.trans ?_
  have hz : Integrable (fun x => G n x - g x) volume := (hG n).sub hg
  have hle : (∫ x, |F n x - f x|) ≤ ∫ x, H n x + (G n x - g x) := by
    apply integral_mono ((hF n).sub hf).abs ((hi n).add hz)
    intro x
    simp only [Pi.add_apply,Pi.sub_apply,H]
    linarith [show Z n x = |F n x - f x| - (G n x - g x) from rfl,abs_nonneg (Z n x)]
  rwa [integral_add (hi n) hz,integral_sub (hG n) hg,he,sub_self,add_zero] at hle

end SharpV9
