import SharpV9.CoreCalc

/-! A compact flux has zero integral after subtracting its Gaussian drift.
Applying this to the product of a density, a multiplier and a test derivative
gives the integration by parts formula for the tilted generator. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

def DirDiff (j : Fin p) (F D : Vector p → ℝ) : Prop :=
  ∀ g, HasDerivAt (fun s => F (unitLine g j s)) (D g) 0

theorem gaussian_flux (j : Fin p) {F H : Vector p → ℝ}
    (hf : CompactFn F) (hh : CompactFn H)
    (hd : DirDiff j F (fun g => g j * F g + H g)) :
    (∫ g, H g ∂standardGaussian p) = 0 := by
  have hi := mul_compact (continuous_apply j) hf
  have hj := compact_add hi hh
  have he (g : Vector p) : HasDerivAt (fun s => F (Function.update g j s))
      (g j * F g + H g) (g j) := by
    have ha := hd g
    have hb : HasDerivAt (fun s => F (unitLine g j s)) (g j * F g + H g) (g j-g j) := by
      rw [sub_self]; exact ha
    have hc := hb.comp (h:=fun s => s - g j) (g j) ((hasDerivAt_id' (g j)).sub_const (g j))
    simp only [Function.comp_def,mul_one,unitLine] at hc
    simp_rw [update_line]
    exact hc
  have eq := standardGaussian_coordinate_stein j he hf.cont.measurable hj.cont.measurable
    (compact_bound hf) (compact_bound hj)
  rw [integral_add (compact_int hi) (compact_int hh)] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

structure TiltDrift (W : Vector p → ℝ) (b : Fin p → Vector p → ℝ) : Prop where
  cont : Continuous W
  drift : ∀ j, Continuous (b j)
  law : ∀ j, DirDiff j W (fun g => W g * (b j g + g j))

def genTerm (b : Fin p → Vector p → ℝ) (f : TestCore p) (j : Fin p) (g : Vector p) :=
  pd j (pd j f.val) g + b j g * pd j f.val g

def generator (b : Fin p → Vector p → ℝ) (f : TestCore p) (g : Vector p) :=
  ∑ j, genTerm b f j g

theorem gen_compact {W : Vector p → ℝ} {b : Fin p → Vector p → ℝ}
    (h : TiltDrift W b) (f : TestCore p) (j : Fin p) : CompactFn (genTerm b f j) :=
  compact_add (compact_pd (corePartial f j) j) (mul_compact (h.drift j) (compact_pd f j))

theorem generator_compact {W : Vector p → ℝ} {b : Fin p → Vector p → ℝ}
    (h : TiltDrift W b) (f : TestCore p) : CompactFn (generator b f) :=
  compact_sum (genTerm b f) (gen_compact h f)

theorem generator_ibp {W : Vector p → ℝ} {b : Fin p → Vector p → ℝ}
    (h : TiltDrift W b) (f : TestCore p) {φ : Vector p → ℝ} {d : Fin p → Vector p → ℝ}
    (hc : Continuous φ) (hd : ∀ j, Continuous (d j)) (hφ : ∀ j, DirDiff j φ (d j)) :
    (∫ g, W g * (generator b f g * φ g + ∑ j, pd j f.val g * d j g) ∂standardGaussian p) = 0 := by
  let H := fun j g => W g * (genTerm b f j g * φ g + pd j f.val g * d j g)
  have hi (j) : CompactFn (H j) := mul_compact h.cont (compact_add
    (compact_mul (gen_compact h f j) hc) (compact_mul (compact_pd f j) (hd j)))
  have hz (j) : (∫ g, H j g ∂standardGaussian p) = 0 := by
    apply gaussian_flux j (mul_compact h.cont (compact_mul (compact_pd f j) hc)) (hi j)
    intro g
    have hh := (h.law j g).mul ((pd_line (corePartial f j).property.1 g j).mul (hφ j g))
    simp only [unitLine_zero] at hh
    convert hh using 1
    simp only [H,genTerm,corePartial]
    ring
  simp only [generator,Finset.sum_mul,←Finset.sum_add_distrib,Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _ => compact_int (hi j))]
  exact Finset.sum_eq_zero fun j _ => hz j
end SharpV9
