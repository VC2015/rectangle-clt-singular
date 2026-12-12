import SharpV9.WeightedIBP

/-! Commuting a derivative with the generator produces the Hessian of
the potential. Applying the same integration formula to each partial of
the test recovers the squared Hilbert–Schmidt norm. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

variable {W : Vector p → ℝ} {b : Fin p → Vector p → ℝ}
  {V : Fin p → Fin p → Vector p → ℝ}

def genGrad (b : Fin p → Vector p → ℝ) (V : Fin p → Fin p → Vector p → ℝ)
    (f : TestCore p) (j : Fin p) (g : Vector p) :=
  generator b (corePartial f j) g - ∑ k, V j k g * pd k f.val g

theorem genGrad_cont (h : TiltDrift W b) (hv : ∀ j k, Continuous (V j k))
    (f : TestCore p) (j : Fin p) : Continuous (genGrad b V f j) :=
  (generator_compact h (corePartial f j)).cont.sub
    (continuous_finset_sum _ fun k _ => (hv j k).mul (compact_pd f k).cont)

theorem generator_commute (hd : ∀ j k, DirDiff j (b k) (fun g => -V j k g))
    (f : TestCore p) (j : Fin p) : DirDiff j (generator b f) (genGrad b V f j) := by
  intro g
  unfold genGrad generator
  rw [←Finset.sum_sub_distrib]
  apply HasDerivAt.sum
  intro k _
  have h1 := pd_line (pd_smooth (pd_smooth f.property.1 k) k) g j
  have h2 := (hd j k g).mul (pd_line (pd_smooth f.property.1 k) g j)
  rw [unitLine_zero] at h2
  have hh := h1.add h2
  rw [pd_comm (pd_smooth f.property.1 k) j k,pd_comm f.property.1 j k] at hh
  convert hh using 1
  simp only [genTerm,corePartial]
  ring

def bochnerEnergy (V : Fin p → Fin p → Vector p → ℝ) (f : TestCore p) (g : Vector p) :=
  ∑ j, (pd j f.val g * (∑ k, V j k g * pd k f.val g) + ∑ k, (pd k (pd j f.val) g)^2)

theorem bochner_identity (h : TiltDrift W b) (hv : ∀ j k, Continuous (V j k))
    (hd : ∀ j k, DirDiff j (b k) (fun g => -V j k g)) (f : TestCore p) :
    let E := fun g => W g * ((generator b f g)^2 - bochnerEnergy V f g)
    Integrable E (standardGaussian p) ∧ (∫ g, E g ∂standardGaussian p) = 0 := by
  intro E
  let F := fun g => W g * (generator b f g * generator b f g +
    ∑ j, pd j f.val g * genGrad b V f j g)
  let G := fun j g => W g * (generator b (corePartial f j) g * pd j f.val g +
    ∑ k, pd k (pd j f.val) g * pd k (pd j f.val) g)
  have hf : Integrable F (standardGaussian p) :=
    compact_int (mul_compact h.cont (compact_add
      (compact_mul (generator_compact h f) (generator_compact h f).cont)
      (compact_sum _ fun j => compact_mul (compact_pd f j) (genGrad_cont h hv f j))))
  have hg (j) : Integrable (G j) (standardGaussian p) :=
    compact_int (mul_compact h.cont (compact_add
      (compact_mul (generator_compact h (corePartial f j)) (compact_pd f j).cont)
      (compact_sum _ fun k => compact_mul (compact_pd (corePartial f j) k)
        (compact_pd (corePartial f j) k).cont)))
  have hf0 : (∫ g, F g ∂standardGaussian p) = 0 :=
    generator_ibp h f (generator_compact h f).cont (genGrad_cont h hv f) (generator_commute hd f)
  have hg0 (j) : (∫ g, G j g ∂standardGaussian p) = 0 :=
    generator_ibp h (corePartial f j) (compact_pd f j).cont
      (d:=fun k => pd k (pd j f.val)) (fun k => (compact_pd (corePartial f j) k).cont)
      (fun k g => pd_line (pd_smooth f.property.1 j) g k)
  have he : E = fun g => F g - ∑ j, G j g := by
    funext g
    unfold E F G bochnerEnergy genGrad
    rw [←Finset.mul_sum,←mul_sub]
    congr 1
    simp only [sq,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp_rw [mul_comm (generator b (corePartial f _) g) (pd _ f.val g)]
    ring
  rw [he]
  have hs := integrable_finset_sum Finset.univ fun j _ => hg j
  refine ⟨hf.sub hs,?_⟩
  rw [integral_sub hf hs,hf0,integral_finset_sum _ (fun j _ => hg j)]
  simp only [hg0,Finset.sum_const_zero,sub_zero]
end SharpV9
