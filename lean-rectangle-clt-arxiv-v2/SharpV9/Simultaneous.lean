import SharpV9.PairMGF

/-! A common envelope for all pairs follows by summing both exponential
moments. A tangent bound avoids any measurable choice of a tail cutoff. -/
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

theorem exp_cover (a x : ℝ) :
    |x| ≤ a + (Real.exp x + Real.exp (-x)) / Real.exp a := by
  have he : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hh := Real.add_one_le_exp (|x|-a)
  rw [Real.exp_sub] at hh
  linarith only [hh, div_le_div_of_nonneg_right he (Real.exp_pos a).le]

theorem pair_count_exp (hp : 1 ≤ p) :
    (Fintype.card (Face p × Face p) : ℝ) * (2*Real.exp (2*dimensionLog p)) ≤
      Real.exp (6*dimensionLog p) := by
  rw [Fintype.card_prod,Nat.cast_mul,face_count,
    show 6*dimensionLog p = (2*dimensionLog p+2*dimensionLog p)+2*dimensionLog p by ring,
    Real.exp_add,Real.exp_add]
  have h := log_card_lt hp
  push_cast at h
  have h' := mul_self_le_mul_self (by positivity) h.le
  apply le_trans _ (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le)
  linarith only [show 0 ≤ (p:ℝ)^2 * Real.exp (2*dimensionLog p) by positivity]

theorem group_envelope (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    ∃ Z : Vector p → ℝ, Continuous Z ∧ (∀ x, 0 ≤ Z x) ∧
      Integrable Z (groupLaw μ ξ t g b) ∧
      (∫ x, Z x ∂groupLaw μ ξ t g b) ≤ 7*dimensionLog p ∧
      ∀ x j k, |signs x j + signs x k| ≤
        (Z x / Real.sqrt (dimensionLog p)) * Real.sqrt (1+corr A j k) + 4*δ*Z x := by
  let ν := groupLaw μ ξ t g b
  letI : IsProbabilityMeasure ν := group_probability h g b ht
  let L := dimensionLog p
  have hl : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hδ := h.delta_pos hp hu
  have hs (j k) : 0 < pairScale A δ j k := by unfold pairScale; positivity
  let c (q : Face p × Face p) := 1 / pairScale A δ q.1 q.2
  let E (q : Face p × Face p) (x : Vector p) := Real.exp (c q * facePair q.1 q.2 x) +
    Real.exp (-(c q) * facePair q.1 q.2 x)
  have he (q) : Integrable (E q) ν ∧ (∫ x, E q x ∂ν) ≤ 2*Real.exp (2*L) := by
    have hc : |c q| = 1 / pairScale A δ q.1 q.2 := abs_of_pos (one_div_pos.mpr (hs _ _))
    obtain ⟨hi,ha⟩ := group_pair_mgf h hp hu A hA g b ht q.1 q.2 hc
    obtain ⟨hj,hb⟩ := group_pair_mgf h hp hu A hA g b ht q.1 q.2
      (c:= -c q) (by rw [abs_neg,hc])
    refine ⟨hi.add hj,?_⟩
    unfold E ν
    rw [integral_add hi hj,two_mul]
    exact add_le_add ha hb
  have hn (q x) : 0 ≤ E q x := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  let S := fun x => ∑ q, E q x
  have hi : Integrable S ν := integrable_finset_sum _ (fun q _ => (he q).1)
  have hb : (∫ x, S x ∂ν) ≤ Real.exp (6*L) := by
    unfold S
    rw [integral_finset_sum _ (fun q _ => (he q).1)]
    apply (Finset.sum_le_sum (fun q _ => (he q).2)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact pair_count_exp hp
  let Z := fun x => 6*L + S x / Real.exp (6*L)
  refine ⟨Z,?_,?_,(integrable_const _).add (hi.div_const _),?_,?_⟩
  · have hS : Continuous S := by
      apply continuous_finset_sum
      intro q _
      have hq := facePair_cont q.1 q.2
      exact (Real.continuous_exp.comp (continuous_const.mul hq)).add
        (Real.continuous_exp.comp (continuous_const.mul hq))
    exact continuous_const.add (hS.div_const _)
  · intro x
    have hS : 0 ≤ S x := Finset.sum_nonneg fun q _ => hn q x
    unfold Z
    positivity
  · change (∫ x, 6*L + S x / Real.exp (6*L) ∂ν) ≤ 7*L
    rw [integral_add (integrable_const _) (hi.div_const _),integral_const,
      measureReal_univ_eq_one,one_smul,integral_div]
    linarith only [hl,(div_le_one (Real.exp_pos _)).mpr hb]
  · intro x j k
    have hq : E (j,k) x ≤ S x :=
      Finset.single_le_sum (f:=fun q => E q x) (fun q _ => hn q x) (Finset.mem_univ _)
    have he' : |c (j,k)*facePair j k x| ≤ Z x := by
      apply (exp_cover (6*L) _).trans
      rw [← neg_mul]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hq (Real.exp_pos _).le)
    rw [abs_mul,abs_of_pos (one_div_pos.mpr (hs j k) : 0 < c (j,k)),
      div_mul_eq_mul_div,one_mul] at he'
    apply ((div_le_iff₀ (hs j k)).mp he').trans
    unfold pairScale
    exact le_of_eq (by ring)
end SharpV9
