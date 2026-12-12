import RectangleCLTArxivV1.SupplementalHPositiveEdgeAveraged
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! V9 H.1, Step 7. From the v1 Gaussian edge estimate to the weighted
hard ridge, averaged over an absolutely continuous random threshold.
The identification with the smooth mixed derivative is separate. -/
noncomputable section
namespace SharpV9
open MeasureTheory ProbabilityTheory Set RectangleCLT RectangleCLT.Companion.SplitV4
open RectangleCLT.Companion.SignedSurface RectangleCLTArxivV1
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem angle_bound {ρ : ℝ} (hl : -1 ≤ ρ) (hu : ρ ≤ 1) :
    (1-ρ)*Real.sqrt (1+ρ) ≤ Real.arccos ρ * Real.sqrt (1-ρ^2) := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.arccos ρ)
  rw [Real.cos_arccos hl hu] at hcos
  have h := Real.sqrt_le_iff.mpr ⟨Real.arccos_nonneg ρ,
    show 1-ρ ≤ (Real.arccos ρ)^2 by linarith [sq_nonneg (Real.arccos ρ)]⟩
  have hn := sub_nonneg.mpr hu
  rw [show 1-ρ^2 = (1-ρ)*(1+ρ) by ring,Real.sqrt_mul hn, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((Real.sq_sqrt hn).ge.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)

def hardPair {m r : ℕ} (u : Fin m → Vector r) (b : Vector m) (q : Fin m × Fin m) : ℝ :=
  if q.1 < q.2 then (1-faceDot (u q.1) (u q.2)) * Real.sqrt (1+faceDot (u q.1) (u q.2)) *
      hardGaussianRidgeDensity u b q.1 q.2 else 0

theorem hardPair_sandwich {m r : ℕ} (u : Fin m → Vector r) (b : Vector m)
    (hu : ∀ i,vectorNormSq (u i)=1) (q : Fin m × Fin m) :
    0 ≤ hardPair u b q ∧ hardPair u b q ≤ positiveEdgeTubeCoefficient u b 0 q := by
  classical
  by_cases hq : q.1 < q.2
  · let x := projectionEuclideanVector (u q.1)
    let y := projectionEuclideanVector (u q.2)
    have hx : ⟪x,x⟫_ℝ = 1 := by
      rw [show ⟪x,x⟫_ℝ = faceDot (u q.1) (u q.1) from (faceDot_eq_euclidean_inner _ _).symm]
      simpa only [faceDot, vectorNormSq, pow_two] using hu q.1
    have hy : ⟪y,y⟫_ℝ = 1 := by
      rw [show ⟪y,y⟫_ℝ = faceDot (u q.2) (u q.2) from (faceDot_eq_euclidean_inner _ _).symm]
      simpa only [faceDot, vectorNormSq, pow_two] using hu q.2
    have hx' : ‖x‖ = 1 := by nlinarith [real_inner_self_eq_norm_sq x, norm_nonneg x]
    have hy' : ‖y‖ = 1 := by nlinarith [real_inner_self_eq_norm_sq y, norm_nonneg y]
    have hb := abs_real_inner_le_norm x y
    rw [hx',hy',one_mul] at hb
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    have he : faceDot (u q.1) (u q.2) = ⟪x,y⟫_ℝ := faceDot_eq_euclidean_inner _ _
    have hh := hardGaussianRidgeDensity_nonneg u b q.1 q.2
    unfold hardPair positiveEdgeTubeCoefficient
    rw [if_pos hq, if_neg hq.ne, he]
    refine ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg _)) hh, ?_⟩
    by_cases hnd : x+y ≠ 0 ∧ x-y ≠ 0
    · rw [if_pos hnd, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right (angle_bound hl hr) hh
    · rw [if_neg hnd]
      simp only [not_and_or, not_not] at hnd
      rcases hnd with e|e
      · have hxy : ⟪x,y⟫_ℝ = -1 := by rw [eq_neg_of_add_eq_zero_left e, inner_neg_left, hy]
        simp [hxy]
      · have hxy : ⟪x,y⟫_ℝ = 1 := by rw [sub_eq_zero.mp e, hy]
        simp [hxy]
  · simp only [hardPair, if_neg hq]
    exact ⟨le_rfl, positiveEdgeTubeCoefficient_nonneg _ _ _ _⟩

def ridgeMass {m r : ℕ} (ν : Measure (Vector r)) (u : Fin m → Vector r)
    (σ : ℝ) (a : Vector m) : ℝ :=
  ∫ x, ∑ q : Fin m × Fin m, hardPair u (fun j => (a j-faceDot (u j) x)/σ) q ∂ν

theorem ridgeMass_measurable {m r : ℕ} (ν : Measure (Vector r)) [IsProbabilityMeasure ν]
    (u : Fin m → Vector r) (σ : ℝ) : Measurable (ridgeMass ν u σ) := by
  have ht : Measurable (fun z : Vector m × Vector r => fun j => (z.1 j-faceDot (u j) z.2)/σ) := by
    apply measurable_pi_lambda
    intro j
    have hj : Measurable (fun z : Vector m × Vector r => z.1 j) := (measurable_pi_apply j).comp measurable_fst
    exact (hj.sub ((measurable_thresholdDot (u j)).comp measurable_snd)).div_const σ
  have hF : Measurable (fun z : Vector m × Vector r =>
      ∑ q : Fin m × Fin m, hardPair u (fun j => (z.1 j-faceDot (u j) z.2)/σ) q) := by
    apply Finset.measurable_sum
    intro q _
    unfold hardPair
    split_ifs
    · exact measurable_const.mul ((measurable_hardGaussianRidgeDensity u q.1 q.2).comp ht)
    · exact measurable_const
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

/-- The factor t⁻¹ in the Gaussian threshold derivatives becomes t^(-1/2).
No rank condition on the family of unit normals is needed for this estimate. -/
theorem weighted_ridge {p m n : ℕ} (hp : 1 ≤ p)
    (ν : Measure (Vector (n+1))) [IsProbabilityMeasure ν]
    (U : Face p → Vector (n+1)) (f : Fin m → Face p)
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hu : ∀ j, vectorNormSq (U (f j))=1)
    (hbase : ∀ (b : Vector m) (s : ℝ),0<s → ν.real (faceLayer (fun j => U (f j)) b s)≤K*s)
    (τ : Measure (Vector m)) [IsProbabilityMeasure τ] (hac : τ ≪ volume) :
    Integrable (ridgeMass ν (fun j => U (f j)) (Real.sqrt t)) τ ∧
    (∫ a, ridgeMass ν (fun j => U (f j)) (Real.sqrt t) a ∂τ) / t ≤
      (1024*Real.pi*Real.exp ((3:ℝ)/2))*Real.exp 128*K*Real.sqrt (dimensionLog p / t) := by
  let u := fun j => U (f j)
  let C := (1024*Real.pi*Real.exp ((3:ℝ)/2))*Real.exp 128*K
  let R := C*(Real.sqrt t*Real.sqrt (dimensionLog p))

  have hedge := ae_positiveEdgeTubeCoefficient_second_concentrated_base hp ν U f hK
    (le_refl (0:ℝ)) (Real.sqrt_pos.mpr ht) hu (fun b s hs => by simpa using hbase b s hs)
  have hm : ∀ᵐ a ∂τ, ‖ridgeMass ν u (Real.sqrt t) a‖ ≤ R := by
    filter_upwards [hac.ae_le hedge] with a ha
    unfold ridgeMass
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x =>
      Finset.sum_nonneg fun q _ => (hardPair_sandwich u _ hu q).1)]
    apply (integral_mono_of_nonneg (ae_of_all _ fun x =>
      Finset.sum_nonneg fun q _ => (hardPair_sandwich u _ hu q).1) ha.1
      (ae_of_all _ fun x => Finset.sum_le_sum fun q _ => (hardPair_sandwich u _ hu q).2)).trans
    simpa only [zero_mul,add_zero] using ha.2
  have hi := (integrable_const (μ := τ) R).mono'
    (ridgeMass_measurable ν u (Real.sqrt t)).aestronglyMeasurable hm
  refine ⟨hi, ?_⟩
  have hh := integral_mono_ae hi (integrable_const R)
    (hm.mono fun a ha => (le_abs_self _).trans ha)
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hh
  apply (div_le_div_of_nonneg_right hh ht.le).trans
  have hL : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  rw [Real.sqrt_div hL]
  change C*(Real.sqrt t*Real.sqrt (dimensionLog p))/t ≤ C*(Real.sqrt (dimensionLog p)/Real.sqrt t)
  apply le_of_eq
  have hh' := Real.sqrt_pos.mpr ht
  field_simp
  linarith only [congrArg (fun z => C * Real.sqrt (dimensionLog p) * z) (Real.sq_sqrt ht.le)]
end SharpV9
