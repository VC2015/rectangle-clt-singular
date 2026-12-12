import SharpV9.TiltLiouville
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! To finish the Liouville argument, convolve a locally integrable function whose coordinate derivatives vanish weakly with a smooth approximate identity. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

open scoped Convolution Topology
open Filter

def WeakFlat (u : Vector p → ℝ) : Prop :=
  ∀ (j : Fin p) (f : TestCore p), (∫ g, pd j f.val g * u g) = 0

def reflectTest (f : TestCore p) (x : Vector p) : TestCore p :=
  ⟨fun y => f.val (x-y), f.property.1.comp (contDiff_const.sub contDiff_id),
    f.property.2.comp_homeomorph (Homeomorph.subLeft x)⟩

theorem reflect_pd (f : TestCore p) (x y : Vector p) (j : Fin p) :
    pd j (reflectTest f x).val y = -pd j f.val (x-y) := by
  have h0 : HasDerivAt (fun s => f.val (unitLine (x-y) j s)) (pd j f.val (x-y)) (-(0:ℝ)) := by
    rw [neg_zero]; exact pd_line f.property.1 _ _
  have h := h0.comp (h:=fun s => -s) 0 ((hasDerivAt_id' (0:ℝ)).neg)
  have e (s : ℝ) : unitLine (x-y) j (-s) = x-unitLine y j s := by
    unfold unitLine
    rw [neg_smul]
    abel
  simp only [Function.comp_def,e,mul_neg,mul_one] at h
  exact (pd_line (reflectTest f x).property.1 y j).unique h

theorem clm_coordinates (F : Vector p →L[ℝ] ℝ) (h : ∀ j, F (Pi.single j 1) = 0) :
    F = 0 := by
  ext v
  have he : v = ∑ j, v j • (Pi.single j 1 : Vector p) := by
    funext k
    simp only [←Pi.single_smul',smul_eq_mul,mul_one,Finset.sum_apply,
      Finset.sum_pi_single,Finset.mem_univ,if_true]
  rw [he,map_sum]
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero,ContinuousLinearMap.zero_apply]

theorem flat_convolution {u : Vector p → ℝ} (hu : LocallyIntegrable u volume)
    (h : WeakFlat u) (f : TestCore p) (x y : Vector p) :
    (f.val ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u) x =
    (f.val ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u) y := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  rw [←convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]
  have hd := f.property.2.hasFDerivAt_convolution_right L hu
    (f.property.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  apply is_const_of_fderiv_eq_zero (𝕜:=ℝ) (fun z => (hd z).differentiableAt)
  intro z
  rw [(hd z).fderiv]
  apply clm_coordinates
  intro j
  rw [convolution_precompR_apply L hu (f.property.2.fderiv ℝ)
    (f.property.1.continuous_fderiv (by simp))]
  change (∫ g, pd j f.val (z-g) * u g) = 0
  have he := h j (reflectTest f z)
  simp only [reflect_pd,neg_mul,integral_neg,neg_eq_zero] at he
  exact he

theorem flat_constant {u : Vector p → ℝ} (hu : LocallyIntegrable u volume)
    (h : WeakFlat u) : ∃ a : ℝ, ∀ᵐ x ∂volume, u x = a := by
  let r : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let φ : ℕ → ContDiffBump (0 : Vector p) := fun n =>
    ⟨r n/2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have hd := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=φ) (K:=2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => show r n ≤ 2*(r n/2) by linarith) hu
  obtain ⟨y,hy⟩ := hd.exists
  refine ⟨u y,?_⟩
  filter_upwards [hd] with x hx
  refine tendsto_nhds_unique (hx.congr (fun n => ?_)) hy
  exact flat_convolution hu h ⟨(φ n).normed volume,(φ n).contDiff_normed,
    (φ n).hasCompactSupport_normed⟩ x y

end SharpV9
