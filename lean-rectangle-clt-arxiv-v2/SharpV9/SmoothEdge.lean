import SharpV9.EdgeCoordinates

/-! The angular coefficient pays for the mixed derivative even when the
normals are exactly parallel. No inverse of the Gaussian factor is needed. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
open RectangleCLT.Companion.SignedSurface
variable {p m n r : ℕ}

theorem angle_mass (A : Matrix (Fin p) (Fin p) ℝ) (f : Fin m ≃ Face p)
    (y : Faces p) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    positiveGammaSoftOrderedPairMass (fun j => factor A (f j)) (fun i => -y (f i)) h (Real.sqrt t) 0 =
      ∑ i, ∑ j, correlationAngleWeight (corr A i j) *
        ∫ g, softEntry h (scoreNoise A t y g) i j ∂standardGaussian p := by
  let u := fun j => factor A (f j)
  let a := fun i => -y (f i)
  let T := fun q : Face p × Face p => correlationAngleWeight (corr A q.1 q.2) *
    ∫ g, softEntry h (scoreNoise A t y g) q.1 q.2 ∂standardGaussian p
  unfold positiveGammaSoftOrderedPairMass
  rw [integral_finset_sum _ (fun q _ =>
    (integrable_gaussian_positive_soft_pair_mass u a hh (Real.sqrt t) 0 q.1 q.2).const_mul _)]
  apply Eq.trans _ (Fintype.sum_prod_type T)
  apply Fintype.sum_equiv (f.prodCongr f)
  intro q
  rw [integral_const_mul]
  simp_rw [soft_reindex A f y h t]
  rfl

theorem smooth_angle_le (A : Matrix (Fin p) (Fin p) ℝ) (hd : ∀ i, corr A i i = 1)
    (f : Fin m ≃ Face p) (y : Faces p) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    smoothRidge A h t y ≤ 1/h^2 *
      positiveGammaSoftOrderedPairMass (fun j => factor A (f j)) (fun i => -y (f i)) h (Real.sqrt t) 0 := by
  rw [angle_mass A f y hh t,smoothRidge,div_le_iff₀ (by norm_num : (0:ℝ)<2),
    mul_right_comm,show 1/h^2*2 = 2/h^2 by ring]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_le_sum fun j _ => pair_angle_le A hd y h t i j

def ridgeConstant := tubeConstant*Real.exp 26/2

theorem ridgeConstant_pos : 0 < ridgeConstant := by
  unfold ridgeConstant tubeConstant
  positivity

theorem smooth_ridge_estimate : SmoothRidgeEstimate ridgeConstant := by
  intro p hp A hd ρ _ K t h hw hK ht hh
  cases p with
  | zero => omega
  | succ n =>
    let f := (Fintype.equivFin (Face (n+1))).symm
    let σ := Real.sqrt t
    have hs : 0 < σ := Real.sqrt_pos.mpr ht
    have hc : 0 < tubeConstant := by unfold tubeConstant; positivity
    obtain ⟨hi,he⟩ := edge_mean_bound hp (factor A) f ρ h hw hK hs
    have hb (y) : smoothRidge A h t y ≤
        (tubeConstant/(2*σ^2)) * edgeMean (factor A) f h σ y := by
      apply (smooth_angle_le A hd f y hh t).trans
      apply (mul_le_mul_of_nonneg_left
        (gamma_edge_bound hp (factor A) f hh hs (factor_unit A hd) y)
        (by positivity : 0 ≤ 1/h^2)).trans_eq
      field_simp
    apply (integral_mono (smoothRidge_integrable ρ A t hh) (hi.const_mul _) hb).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ tubeConstant/(2*σ^2))).trans_eq
    change _ = ridgeConstant * K * Real.sqrt (dimensionLog (n+1)) / σ
    unfold ridgeConstant
    field_simp
    ring
end SharpV9
