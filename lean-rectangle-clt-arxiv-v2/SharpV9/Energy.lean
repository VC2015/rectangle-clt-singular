import SharpV9.Integrate

/-! The dissipative trace is continuous and nonnegative. Its average
over the actual thinning law is therefore well-defined and nonnegative. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

open Matrix

theorem diag_formula (d : Faces p) (hd : ∀ i, 0 < d i) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (hd _).ne',diagonal_one]

theorem traceEnergy_continuous (A : Matrix (Fin p) (Fin p) ℝ) {ℓ τ : ℝ}
    (hl : 0 < ℓ) (ht : 0 < τ) :
    Continuous (fun r : ℝ × Faces p => traceEnergy A ℓ τ r.1 r.2) := by
  have he (i j : Face p) : Continuous (fun r : ℝ × Faces p =>
      faceHessian ℓ (noise A r.1) r.2 i j) :=
    noise_continuous A (weightAction_continuous ℓ (Pi.single j 1) i)
      (fun x => weightAction_norm hl x (Pi.single j 1) i)
  have hi (i : Face p) : Continuous (fun r : ℝ × Faces p =>
      (ridgeDiag ℓ τ (noise A r.1) r.2 i)⁻¹) :=
    ((joint_density A hl i).add continuous_const).inv₀ (fun r => (diag_pos _ hl ht r.2 i).ne')
  unfold traceEnergy
  simp only [diag_formula _ (diag_pos _ hl ht _), Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.diagonal_apply]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  apply continuous_const.mul
  apply continuous_finset_sum
  intro k _
  apply Continuous.mul _ (he k i)
  apply continuous_finset_sum
  intro m _
  apply (he j m).mul
  by_cases h : m = k
  · simp only [if_pos h]
    exact hi _
  · simp only [if_neg h]
    exact continuous_const

def maskEnergy (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (z : Vector p) (v : ℝ) :=
  traceEnergy A s.bandwidth τ t (solvedAt A s.bandwidth_pos hb ht hd t (maskInput s t z v))

theorem maskEnergy_continuous (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) :
    Continuous (fun r : ℝ × Vector p × ℝ => maskEnergy s A hb ht hd r.1 r.2.1 r.2.2) :=
  compose_time (f:=traceEnergy A s.bandwidth τ) (traceEnergy_continuous A s.bandwidth_pos ht)
    (mask_solution_continuous s A hb ht hd)

theorem averaged_energy_nonneg (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) 1) :
    0 ≤ selectorValue μ ξ (maskEnergy s A hb ht hd) t := by
  apply Finset.sum_nonneg
  intro m _
  apply mul_nonneg (Kane.maskWeight_nonneg (thinningProbability_nonneg hm.2)
    (thinningProbability_le_one hm.1) m)
  exact integral_nonneg (fun _ => energy_nonneg A s.bandwidth_pos ht t _)

end SharpV9
