import SharpV9.ScaleCutoff

/-! First fix a cutoff and pass to the smoothing limit. Then increase its radius. The resulting inequality for every scalar multiple of the test forces the weak derivative to vanish. -/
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
universe u
variable (m : TiltModel p)

def TiltModel.dualCost (f : TestCore p) (g : Vector p) := (f.val g)^2 / m.w g

theorem dual_integrable (f : TestCore p) : Integrable (m.dualCost f) volume := by
  unfold TiltModel.dualCost
  simp only [div_eq_mul_inv]
  exact compact_vol (compact_mul
    (compact_square (show CompactFn f.val from ⟨f.property.1.continuous,f.property.2⟩))
    ((model_w_cont m).inv₀ fun g => (model_w_pos m g).ne'))

theorem dual_bound (f χ : TestCore p) (cover : ∀ g, f.val g * χ.val g = f.val g)
    (j : Fin p) (k : ℝ) {U : Vector p → ℝ} (hU : ContDiff ℝ ∞ U) :
    k * (∫ g, pd j f.val g * U g) ≤ (∫ g, m.dualCost f g) +
      k^2 * (∫ g, m.gradEnergy χ U g) := by
  have hf : CompactFn f.val := ⟨f.property.1.continuous,f.property.2⟩
  rw [←neg_neg (∫ g, pd j f.val g * U g),←volume_ibp f hU,mul_neg,←neg_mul,
    ←integral_const_mul,←integral_const_mul,←integral_add (dual_integrable m f)
      ((grad_integrable m χ hU).const_mul (k^2))]
  refine integral_mono ((compact_vol (compact_mul hf (pd_smooth hU j).continuous)).const_mul (-k))
    ((dual_integrable m f).add ((grad_integrable m χ hU).const_mul (k^2))) ?_
  intro g
  have hw := model_w_pos m g
  have hj : m.w g * (χ.val g * pd j U g)^2 ≤ m.gradEnergy χ U g :=
    Finset.single_le_sum (f:=fun i => m.w g * (χ.val g * pd i U g)^2)
      (fun i _ => mul_nonneg hw.le (sq_nonneg _)) (Finset.mem_univ j)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hj (sq_nonneg k)) (m.dualCost f g))
  change -k * (f.val g * pd j U g) ≤ _
  unfold TiltModel.dualCost
  rw [show -k * (f.val g * pd j U g) = -k * f.val g * (χ.val g * pd j U g) by
    rw [mul_assoc (-k), ←mul_assoc (f.val g) (χ.val g),cover]]
  rw [div_add' _ _ _ hw.ne', le_div_iff₀ hw]
  nlinarith only [sq_nonneg (f.val g + k*m.w g*(χ.val g * pd j U g)),
    sq_nonneg (f.val g),sq_nonneg (k*m.w g*(χ.val g * pd j U g))]

def SmoothLimit (m : TiltModel p) (u : Vector p → ℝ) : Prop :=
  ∃ φ : ℕ → TestCore p,
    (∀ χ, Tendsto (fun n => ∫ g, m.errEnergy χ (m.err u (φ n)) g) atTop (𝓝 0)) ∧
    (∀ χ, Tendsto (fun n => ∫ g, m.edgeEnergy χ (m.reg u (φ n)) g)
      atTop (𝓝 (∫ g, m.edgeEnergy χ u g))) ∧
    (∀ j (f : TestCore p), Tendsto (fun n => ∫ g, pd j f.val g * m.reg u (φ n) g)
      atTop (𝓝 (∫ g, pd j f.val g * u g)))

theorem weak_flat_of_limit {u : Vector p → ℝ} (hu : MemLp u 2 m.μ)
    (h : Stationary m u) (hs : SmoothLimit m u) : WeakFlat u := by
  obtain ⟨φ,hr,he,hd⟩ := hs
  intro j f
  let I := ∫ g, pd j f.val g * u g
  let C := ∫ g, m.dualCost f g
  have bound (k : ℝ) : k * I ≤ C := by
    have ht := (((cut_edge_limit m hu).const_mul 4).const_mul (k^2)).const_add C
    have ht' : Tendsto (fun n => C + k^2 * (4 * ∫ g, m.edgeEnergy (bigCut p n) u g))
        atTop (𝓝 C) := by simpa using ht
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht' ?_
    filter_upwards [cut_covers f] with n hn
    let χ := bigCut p n
    have hb := ((((he χ).const_mul 4).add (hr χ)).const_mul (k^2)).const_add C
    rw [add_zero] at hb
    refine le_of_tendsto_of_tendsto' ((hd j f).const_mul k) hb fun r => ?_
    exact (dual_bound m f χ hn j k (reg_smooth m hu (φ r))).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (cutoff_energy m hu h (φ r) χ) (sq_nonneg k)) _)
  by_contra hn
  have hc := bound ((C+1)/I)
  rw [div_mul_cancel₀ _ hn] at hc
  linarith

def TiltSmoothLimit : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ m : TiltModel p, (∀ j, (m.A*m.A.transpose) j j = 1) →
    m.t ∈ Ioo (0:ℝ) (1/2) → ∀ u, MemLp u 2 m.μ → Stationary m u → SmoothLimit m u

theorem weak_flat_of_smoothing (h : TiltSmoothLimit) : WeakFlatTarget :=
  fun hp m ha ht u hu hs => weak_flat_of_limit m hu hs (h hp m ha ht u hu hs)

theorem H1_of_smoothing (h : TiltSmoothLimit) : H1Target.{u} :=
  H1_of_weak_flat (weak_flat_of_smoothing h)

theorem unrestricted_of_smoothing (h : TiltSmoothLimit) : UnrestrictedCLT.{u} :=
  unrestricted_of_H1 (H1_of_smoothing h)

end SharpV9
