import SharpV9.TiltIntegral

/-! Coordinate calculus on the compact core. Commuting the second
partials of each gradient component will give the Bochner identity. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : ℕ}

def pd (j : Fin p) (f : Vector p → ℝ) (g : Vector p) :=
  fderiv ℝ f g (Pi.single j 1)

def unitLine (g : Vector p) (j : Fin p) (s : ℝ) := g + s • (Pi.single j 1 : Vector p)

@[simp]
theorem unitLine_zero (g : Vector p) (j : Fin p) : unitLine g j 0 = g := by
  simp [unitLine]

theorem pd_line {f : Vector p → ℝ} (hf : ContDiff ℝ ∞ f) (g : Vector p) (j : Fin p) :
    HasDerivAt (fun s => f (unitLine g j s)) (pd j f g) 0 := by
  have h : HasDerivAt (unitLine g j) (Pi.single j 1) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const
      (Pi.single j 1 : Vector p)).const_add g)
  have hd := (hf.differentiable (by simp) (unitLine g j 0)).hasFDerivAt.comp_hasDerivAt 0 h
  rw [unitLine_zero] at hd
  exact hd

theorem pd_smooth {f : Vector p → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin p) :
    ContDiff ℝ ∞ (pd j f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem pd_comm {f : Vector p → ℝ} (hf : ContDiff ℝ ∞ f) (j k : Fin p) :
    pd j (pd k f) = pd k (pd j f) := by
  funext g
  have h := ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) g).hasFDerivAt
  have he (a b : Fin p) : pd a (pd b f) g =
      fderiv ℝ (fderiv ℝ f) g (Pi.single a 1) (Pi.single b 1) := by
    have hh := (h.clm_apply (hasFDerivAt_const (Pi.single b 1 : Vector p) g)).fderiv
    unfold pd
    rw [hh]
    simp
  rw [he,he]
  exact (hf.contDiffAt (x:=g)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) _ _

def corePartial (f : TestCore p) (j : Fin p) : TestCore p :=
  ⟨pd j f.val,pd_smooth f.property.1 j,f.property.2.fderiv_apply ℝ _⟩

structure CompactFn (f : Vector p → ℝ) : Prop where
  cont : Continuous f
  supp : HasCompactSupport f

theorem compact_pd (f : TestCore p) (j : Fin p) : CompactFn (pd j f.val) :=
  ⟨(corePartial f j).property.1.continuous,(corePartial f j).property.2⟩

theorem compact_mul {u v : Vector p → ℝ} (hu : CompactFn u) (hv : Continuous v) :
    CompactFn (fun g => u g * v g) :=
  ⟨hu.cont.mul hv,hu.supp.mul_right (f':=v)⟩

theorem mul_compact {u v : Vector p → ℝ} (hu : Continuous u) (hv : CompactFn v) :
    CompactFn (fun g => u g * v g) :=
  ⟨hu.mul hv.cont,hv.supp.mul_left (f:=u)⟩

theorem compact_add {u v : Vector p → ℝ} (hu : CompactFn u) (hv : CompactFn v) :
    CompactFn (fun g => u g + v g) := ⟨hu.cont.add hv.cont,hu.supp.add hv.supp⟩

theorem compact_sum {ι : Type} [Fintype ι] (f : ι → Vector p → ℝ)
    (hf : ∀ j, CompactFn (f j)) : CompactFn (fun g => ∑ j, f j g) := by
  suffices ∀ s : Finset ι, CompactFn (fun g => ∑ j ∈ s, f j g) from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨continuous_const,HasCompactSupport.zero⟩
  | @insert j s h ih => simp only [Finset.sum_insert h]; exact compact_add (hf j) ih

theorem compact_int {f : Vector p → ℝ} (hf : CompactFn f) :
    Integrable f (standardGaussian p) := hf.cont.integrable_of_hasCompactSupport hf.supp

theorem compact_bound {f : Vector p → ℝ} (hf : CompactFn f) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  simpa only [Real.norm_eq_abs] using hf.supp.exists_bound_of_continuous hf.cont
end SharpV9
