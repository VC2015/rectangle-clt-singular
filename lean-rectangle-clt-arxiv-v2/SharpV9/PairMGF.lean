import SharpV9.PairVariance

/-! The variance term in Bernstein's estimate measures the distance to
opposition, even when the covariance matrix has a kernel. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

theorem facePair_exp (h : BoundedIndependentHypotheses μ ξ δ) (j k : Face p)
    {c : ℝ} (hb : |c| * (2*δ) ≤ 1) :
    Integrable (fun w => Real.exp (c * facePair j k (sumVector ξ w))) μ ∧
    (∫ w, Real.exp (c * facePair j k (sumVector ξ w)) ∂μ) ≤
      Real.exp (c^2 * ∑ i, ∫ w, facePair j k (ξ i w)^2 ∂μ) := by
  let X := fun i w => facePair j k (ξ i w)
  have hi (i : Fin n) (a : Face p) : Integrable (fun w => signs (ξ i w) a) μ := by
    refine (integrable_const δ).mono'
      ((continuous_normalDot a).measurable.comp (h.measurable i)).aestronglyMeasurable ?_
    filter_upwards [h.bounded i] with w hw
    exact ((norm_le_pi_norm (signs (ξ i w)) a).trans (signs_norm _)).trans hw
  have hz (i : Fin n) (a : Face p) : (∫ w, signs (ξ i w) a ∂μ) = 0 := by
    cases ha : a.2 <;> simp [signs,normalDot,ha,integral_neg,h.centered]
  have hx i : (∫ w, X i w ∂μ) = 0 := by
    dsimp only [X,facePair]
    rw [integral_add (hi i j) (hi i k),hz,hz,add_zero]
  have hsum (w) : facePair j k (sumVector ξ w) = ∑ i, X i w := by
    cases hj : j.2 <;> cases hk : k.2 <;>
      simp [X,facePair,signs,normalDot,hj,hk,sumVector,Finset.sum_apply,
        Finset.sum_neg_distrib,Finset.sum_add_distrib]
  simp_rw [hsum]
  refine sum_exp (X:=X) (h.independent.comp (fun _ => facePair j k)
    (fun _ => (facePair_cont j k).measurable))
    (fun i => (facePair_cont j k).measurable.comp (h.measurable i))
    (fun i => (hi i j).add (hi i k)) (fun i => (facePair_sq h i j k).1) hx ?_
  intro i
  filter_upwards [h.bounded i] with w hw
  rw [abs_mul]
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ha a : |signs (ξ i w) a| ≤ δ :=
    ((norm_le_pi_norm (signs (ξ i w)) a).trans (signs_norm _)).trans hw
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha j) (ha k))

def pairScale (A : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (j k : Face p) :=
  Real.sqrt (1+corr A j k) / Real.sqrt (dimensionLog p) + 4*δ

theorem group_pair_mgf (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (j k : Face p)
    {c : ℝ} (hc : |c| = 1 / pairScale A δ j k) :
    Integrable (fun x => Real.exp (c * facePair j k x)) (groupLaw μ ξ t g b) ∧
    (∫ x, Real.exp (c * facePair j k x) ∂groupLaw μ ξ t g b) ≤ Real.exp (2*dimensionLog p) := by
  letI := bernoulliArrayLaw_isProbability μ ξ h.measurable t ht.1 (by linarith [ht.2])
  have hδ := h.delta_pos hp hu
  have hl : 0 < dimensionLog p := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hs : 0 < pairScale A δ j k := by unfold pairScale; positivity
  have hb : |c| * (2*(2*δ)) ≤ 1 := by
    rw [hc,div_mul_eq_mul_div,div_le_iff₀ hs]
    unfold pairScale
    linarith [div_nonneg (Real.sqrt_nonneg (1+corr A j k)) (Real.sqrt_nonneg (dimensionLog p))]
  have hd : |c| * Real.sqrt (1+corr A j k) ≤ Real.sqrt (dimensionLog p) := by
    rw [hc,div_mul_eq_mul_div,div_le_iff₀ hs,one_mul,mul_comm]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hl)).mp (by unfold pairScale; linarith)
  have h2 := (sq_le_sq₀ (mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mpr hd
  have hr : 0 ≤ 1+corr A j k := by linarith [(corr_bounds A (signed_unit hu A hA) j k).1]
  rw [mul_pow,sq_abs,Real.sq_sqrt hr,Real.sq_sqrt hl.le] at h2
  obtain ⟨hi,he⟩ := facePair_exp (group_hyp h g b ht) j k hb
  have hm := (((facePair_cont j k).measurable.const_mul c).exp).aestronglyMeasurable
    (μ:=groupLaw μ ξ t g b)
  refine ⟨(integrable_map_measure hm (group_total_measurable g b).aemeasurable).mpr hi,?_⟩
  rw [groupLaw,integral_map (group_total_measurable g b).aemeasurable hm]
  apply he.trans
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (group_pair_variance h hu A hA g b ht j k) (sq_nonneg c)).trans
  linarith only [h2]
end SharpV9
