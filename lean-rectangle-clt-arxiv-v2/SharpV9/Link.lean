import SharpV9.Raw

/-! The comparison is now on exactly the shifted path used in the
reduction to H.1. The paper uses the negative of the logistic smoother. -/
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

open FaceSmoother

theorem logistic_input (s : FaceSmoother p) (hs : s.faces = Finset.univ)
    (x y : Vector p) (v : ℝ) :
    logistic s.bandwidth (faceInput s x (shiftWidth s) v + signs y) =
    (s.shiftOffsets (shiftWidth s*v)).F (x+y) := by
  simp only [logistic, mass,F,FaceWeights.F,FaceWeights.T,weights,faceInput,
    shiftOffsets,faceScore,signs,hs,Finset.mem_univ,ite_true,normalDot_add,Pi.add_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring_nf

theorem fixed_as_test (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (hs : s.faces = Finset.univ)
    (A : Matrix (Fin p) (Fin p) ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (v : ℝ) :
    (∫ x, test s.bandwidth (noise A t) (faceInput s x (shiftWidth s) v) ∂rawLaw μ ξ t) =
      -fixedPath (s.shiftOffsets (shiftWidth s*v)) μ ξ A t := by
  letI := raw_probability h ht
  let r := s.shiftOffsets (shiftWidth s*v)
  let G := gaussianLaw (interpolatedGaussianFactor A t)
  have hi := fixed_integrable r (rawLaw μ ξ t) G
  have e (x : Vector p) : test s.bandwidth (noise A t) (faceInput s x (shiftWidth s) v) =
      -(∫ z, r.F (x+z) ∂G) := by
    let u := faceInput s x (shiftWidth s) v
    have hm : Measurable (fun z => logistic s.bandwidth (u+z)) :=
      (logistic_continuous s.bandwidth).measurable.comp (measurable_const.add measurable_id)
    rw [test,noise,integral_map signs_continuous.measurable.aemeasurable hm.aestronglyMeasurable]
    simp only [u,logistic_input s hs]
    rfl
  simp only [e,integral_neg]
  rw [←integral_prod _ hi,fixedPath,interpolationLaw_eq_conv_arraySum μ ξ h.measurable A
    ht.1 (by linarith [ht.2]),Measure.conv,integral_map (measurable_fst.add measurable_snd).aemeasurable
      (s.shiftOffsets (shiftWidth s*v)).continuous_F.aestronglyMeasurable]
  rfl

theorem shifted_as_test (h : BoundedIndependentHypotheses μ ξ δ)
    (s : FaceSmoother p) (hs : s.faces = Finset.univ)
    (A : Matrix (Fin p) (Fin p) ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (∫ x, test s.bandwidth (noise A t) x ∂inputLaw s μ ξ t) =
      -shiftedPath s μ ξ A t := by
  letI := raw_probability h ht
  have hi := test_integrable ((rawLaw μ ξ t).prod unitShift) (noise A t) s.bandwidth
    (input_continuous s).measurable
  rw [inputLaw,integral_map (input_continuous s).measurable.aemeasurable
    (test_measurable (noise A t) s.bandwidth).aestronglyMeasurable,
    integral_prod_symm _ hi,shiftedPath,intervalIntegral.integral_of_le zero_le_one,
    ←integral_Icc_eq_integral_Ioc]
  simp_rw [fixed_as_test h s hs A ht]
  rw [integral_neg]
  rfl

def valuePath (s : FaceSmoother p) (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (A : Matrix (Fin p) (Fin p) ℝ) {β τ l : ℝ}
    (hb : 0 < β) (hr : 0 < τ) (hl : |l| ≤ s.bandwidth/9) (t : ℝ) :=
  ∫ x, pertTest s.bandwidth β τ l (noise A t) x
    (solve (perturb_lipschitz (noise A t) s.bandwidth_pos hb hr hl) x) ∂inputLaw s μ ξ t

theorem endpoint_actual (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    {g : Fin n → Bool} (hg : Balanced μ ξ g)
    (s : FaceSmoother p) (hs : s.faces = Finset.univ) (hd : δ ≤ s.bandwidth)
    (A : Matrix (Fin p) (Fin p) ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    {β τ l : ℝ} (ha : Admissible s.bandwidth β τ (noise A t)) (hl : |l| ≤ s.bandwidth/9) :
    |valuePath s μ ξ A ha.1 ha.2.1 hl t + shiftedPath s μ ξ A t| ≤
      15 * densityFactor μ ξ A * shiftWidth s := by
  letI := input_probability h s ht
  have hB : s.bandwidth ≤ shiftWidth s :=
    le_mul_of_one_le_right s.bandwidth_pos.le (log_exp_mul_nat_ge_one hp)
  have hw := s.bandwidth_pos.trans_le hB
  have hk : 0 ≤ densityFactor μ ξ A := by
    have h0 := intrinsicBoundaryConstant_pos
    have h1 := zero_le_one.trans (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
    unfold densityFactor shellFactor
    positivity
  have hf := perturb_lipschitz (noise A t) s.bandwidth_pos ha.1 ha.2.1 hl
  have hbd := perturb_bound hp s.bandwidth_pos ha hl
  have he := solve_endpoint _ _ s.bandwidth_pos ha.1 ha.2.1 (by positivity) hl hbd
    (raw_window h hp hg ht A s hd hf hbd)
  rw [shifted_as_test h s hs A ht,sub_neg_eq_add] at he
  apply he.trans
  have ha' : |l| * (4*Real.log 2) ≤ shiftWidth s := by
    have h2 : 4*Real.log 2 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg l),hl,hB,hw]
  unfold shiftWidth at ha' ⊢
  linarith only [mul_le_mul_of_nonneg_right ha' hk]
end SharpV9
