import SharpV9.Damping

/-! For a fixed mask, time changes the score vector by a constant
velocity. We will integrate over the observations and the common
shift on a single probability space. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 240000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix FaceSmoother

theorem heat_continuous (A : Matrix (Fin p) (Fin p) ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    Continuous (fun r : ℝ × Faces p => heatValue A ℓ r.1 r.2) := by
  have he (i j : Face p) : Continuous (fun r : ℝ × Faces p =>
      faceHessian ℓ (noise A r.1) r.2 i j) :=
    noise_continuous A (weightAction_continuous ℓ (Pi.single j 1) i)
      (fun x => weightAction_norm hl x (Pi.single j 1) i)
  unfold heatValue
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul (he j i)

def maskInput (s : FaceSmoother p) (t : ℝ) (z : Vector p) (v : ℝ) :=
  faceInput s (thinningScale t • z) (shiftWidth s) v

theorem maskInput_deriv (s : FaceSmoother p) (z : Vector p) (v t : ℝ) :
    HasDerivAt (fun r => maskInput s r z v) (signs z) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have he (r) : maskInput s r z v i =
      thinningScale r * signs z i - s.offsets i - shiftWidth s*v := by
    change signs (thinningScale r • z) i - _ - _ = _
    rw [signs_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [he]
  simpa only [one_mul] using ((((hasDerivAt_thinningScale t).mul_const (signs z i)).sub_const
    (s.offsets i)).sub_const (shiftWidth s*v))

theorem maskInput_continuous (s : FaceSmoother p) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskInput s r.1 r.2.1 r.2.2) := by
  have hγ : Continuous thinningScale := continuous_const.add continuous_id
  exact (input_continuous s).comp (((hγ.comp continuous_fst).smul
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

def onMask (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) :=
  pathKernel A s.bandwidth_pos hb ht hd t (maskInput s t z v)

def maskVelocity (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) :=
  let y := solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v)
  heatValue A s.bandwidth t y + gradValue s.bandwidth (noise A t) y (signs z)

theorem onMask_deriv (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hp : 0 < t) (z : Vector p) (v : ℝ) :
    HasDerivAt (fun r => onMask s A hb ht hd r z v) (maskVelocity s A hb ht hd t z v) t :=
  pathKernel_deriv A s.bandwidth_pos hb ht hd hp (maskInput_deriv s z v t)

theorem compose_time {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : ℝ → Y → Z} {g : ℝ × X → Y}
    (hf : Continuous (fun q : ℝ × Y => f q.1 q.2)) (hg : Continuous g) :
    Continuous (fun r => f r.1 (g r)) :=
  hf.comp (continuous_fst.prodMk hg)

theorem onMask_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    Continuous (fun r : ℝ × Vector p × ℝ => onMask s A hb ht hd r.1 r.2.1 r.2.2) :=
  compose_time (f:=pathKernel A s.bandwidth_pos hb ht hd)
    (g:=fun r : ℝ × Vector p × ℝ => maskInput s r.1 r.2.1 r.2.2)
    (pathKernel_continuous A s.bandwidth_pos hb ht hd) (maskInput_continuous s)

theorem along_heat (A : Matrix (Fin p) (Fin p) ℝ) {ℓ : ℝ} (hl : 0 < ℓ)
    (Y : ℝ × Vector p × ℝ → Faces p) (hy : Continuous Y) :
    Continuous (fun r : ℝ × Vector p × ℝ => heatValue A ℓ r.1 (Y r) +
      gradValue ℓ (noise A r.1) (Y r) (signs r.2.1)) := by
  have hf : Continuous (fun r => heatValue A ℓ r.1 (Y r)) :=
    compose_time (f:=heatValue A ℓ) (heat_continuous A hl) hy
  apply hf.add
  unfold gradValue
  apply continuous_finset_sum
  intro i _
  have h1 : Continuous (fun r => faceDensity ℓ (noise A r.1) (Y r) i) :=
    compose_time (f:=fun t x => faceDensity ℓ (noise A t) x i) (joint_density A hl i) hy
  exact h1.mul ((continuous_normalDot i).comp (continuous_fst.comp continuous_snd))

theorem maskVelocity_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskVelocity s A hb ht hd r.1 r.2.1 r.2.2) := by
  let Y := fun r : ℝ × Vector p × ℝ =>
    solvedAt A s.bandwidth_pos hb ht hd r.1 (maskInput s r.1 r.2.1 r.2.2)
  have hsol : Continuous (fun r : ℝ × Faces p => solvedAt A s.bandwidth_pos hb ht hd r.1 r.2) :=
    joint_solution A s.bandwidth_pos hb ht hd
  have hy : Continuous Y := compose_time (f:=solvedAt A s.bandwidth_pos hb ht hd)
    (g:=fun r : ℝ × Vector p × ℝ => maskInput s r.1 r.2.1 r.2.2) hsol (maskInput_continuous s)
  unfold maskVelocity
  exact along_heat A s.bandwidth_pos Y hy
end SharpV9
