import SharpV9.Spatial

/-! Absolute drift under the joint law of the mask sum and the common shift. -/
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


def absShift (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (v z : Vector p) :=
  ∫ a, |driftScalar s A hb ht hd t v z a| ∂unitShift

theorem absShift_measurable (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ) :
    Measurable (fun r : Vector p × Vector p => absShift s A hb ht hd t r.1 r.2) := by
  have hm : Measurable (fun q : (Vector p × Vector p) × ℝ => (q.1.1,q.1.2,q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hh := (driftScalar_continuous s A hb ht hd t).measurable.comp hm
  exact hh.abs.stronglyMeasurable.integral_prod_right'.measurable

theorem absShift_bound (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9) (t : ℝ)
    (v z : Vector p) :
    ‖absShift s A hb ht hd t v z‖ ≤ 3/s.bandwidth^2 * ‖v‖ :=
  (norm_integral_le_of_norm_le_const (μ:=unitShift)
    (f:=fun a => |driftScalar s A hb ht hd t v z a|)
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs,abs_abs] using driftScalar_bound s A hb ht hd t v z a)).trans (by simp)

theorem absShift_subadd (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (x y z : Vector p) :
    absShift s A hb ht hd t (x+y) z ≤
      absShift s A hb ht hd t x z + absShift s A hb ht hd t y z := by
  have hc (v : Vector p) := linear_section (F:=driftScalar s A hb ht hd t)
    (driftScalar_continuous s A hb ht hd t) v z
  have hi (v) : Integrable (driftScalar s A hb ht hd t v z) unitShift :=
    (integrable_const _).mono' (hc v).aestronglyMeasurable
      (ae_of_all _ (driftScalar_bound s A hb ht hd t v z))
  unfold absShift
  rw [←integral_add (hi x).abs (hi y).abs]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hi x).abs.add (hi y).abs)
  filter_upwards with a
  simp only [Pi.add_apply,driftScalar,driftDot,signs,FaceSmoother.normalDot_add,mul_add,Finset.sum_add_distrib]

  exact abs_add_le _ _

theorem split_subadd (ν ρ : Measure (Vector p)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hn : Integrable (fun x => ‖x‖) ν) (hr : Integrable (fun x => ‖x‖) ρ)
    {F : Vector p → Vector p → ℝ} (hf : Measurable (fun q : Vector p × Vector p => F q.1 q.2))
    {C : ℝ} (hb : ∀ x y, ‖F x y‖ ≤ C*‖x‖)
    (h0 : ∀ x z, 0 ≤ F x z) (ha : ∀ x y z, F (x+y) z ≤ F x z + F y z) :
    (∫ q, F (q.1+q.2) (q.1+q.2) ∂ν.prod ρ) ≤
      (∫ x, ∫ y, F x (x+y) ∂ρ ∂ν) + (∫ y, ∫ x, F y (y+x) ∂ν ∂ρ) := by
  have hi : Integrable (fun q => F q.1 (q.1+q.2)) (ν.prod ρ) := by
    apply (hn.mul_prod (integrable_const C)).mono'
      (hf.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aestronglyMeasurable
    filter_upwards with q
    exact (hb _ _).trans (mul_comm _ _).le
  have hj : Integrable (fun q => F q.2 (q.1+q.2)) (ν.prod ρ) := by
    apply ((integrable_const C).mul_prod hr).mono'
      (hf.comp (measurable_snd.prodMk (measurable_fst.add measurable_snd))).aestronglyMeasurable
    filter_upwards with q
    exact hb _ _
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => h0 _ _) (hi.add hj) (ae_of_all _ fun _ => ha _ _ _))
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_prod _ hi,integral_prod_symm _ hj]
  exact le_of_eq (by simp only [add_comm])

def groupAbsolute (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) (g : Fin n → Bool) (b : Bool) :=
  ∫ x, ∫ y, absShift s A hb ht hd t x (x+y)
    ∂groupLaw μ ξ t g (!b) ∂groupLaw μ ξ t g b

def absoluteDrift (μ : Measure Ω) (ξ : Fin n → Ω → Vector p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (t : ℝ) := ∫ x, absShift s A hb ht hd t x x ∂rawLaw μ ξ t

theorem group_absolute_split (h : BoundedIndependentHypotheses μ ξ δ) (g : Fin n → Bool)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ)
    {β τ l t : ℝ} (hb : 0 < β) (ht : 0 < τ) (hd : |l| ≤ s.bandwidth/9)
    (hm : t ∈ Icc (0:ℝ) (1/2)) :
    absoluteDrift μ ξ s A hb ht hd t ≤
      groupAbsolute μ ξ s A hb ht hd t g true + groupAbsolute μ ξ s A hb ht hd t g false := by
  letI := group_probability h g true hm
  letI := group_probability h g false hm
  have hm' := absShift_measurable s A hb ht hd t
  have he : Measurable (fun x : Vector p => (x,x)) := measurable_id.prodMk measurable_id
  rw [absoluteDrift,raw_split h g hm]
  rw [integral_map (f:=fun x => absShift s A hb ht hd t x x)
    (measurable_fst.add measurable_snd).aemeasurable (hm'.comp he).aestronglyMeasurable]
  exact split_subadd _ _ (group_norm_integrable h g true hm) (group_norm_integrable h g false hm)
    (F:=absShift s A hb ht hd t) hm' (absShift_bound s A hb ht hd t)
      (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)) (absShift_subadd s A hb ht hd t)

/-- The diagonal is included, so this same maximum controls each coordinate. -/
def normalizedPairMax (hp : 1 ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (x : Vector p) :=
  let i : Face p := (⟨0,hp⟩,true)
  Finset.univ.sup' (show (Finset.univ : Finset (Face p × Face p)).Nonempty from
    ⟨(i,i),Finset.mem_univ _⟩) (fun q => |facePair q.1 q.2 x| / pairScale A δ q.1 q.2)

theorem pair_maximum (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hu : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A*A.transpose = covariance μ (sumVector ξ))
    (g : Fin n → Bool) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    let Z := normalizedPairMax hp A δ
    Continuous Z ∧ (∀ x, 0 ≤ Z x) ∧ Integrable Z (groupLaw μ ξ t g b) ∧
      (∫ x, Z x ∂groupLaw μ ξ t g b) ≤ 7*dimensionLog p ∧
      ∀ x j k, |signs x j + signs x k| ≤
        (Z x / Real.sqrt (dimensionLog p)) * Real.sqrt (1+corr A j k) + 4*δ*Z x := by
  intro Z
  obtain ⟨B,_,_,hi,he,hv⟩ := group_envelope h hp hu A hA g b ht
  have hδ := h.delta_pos hp hu
  have hs (j k) : 0 < pairScale A δ j k := by unfold pairScale; positivity
  have h1 (x) (j k : Face p) : |facePair j k x|/pairScale A δ j k ≤ Z x :=
    Finset.le_sup' (fun q : Face p × Face p => |facePair q.1 q.2 x| / pairScale A δ q.1 q.2)
      (Finset.mem_univ (j,k))
  have h2 (x) : Z x ≤ B x := by
    unfold Z normalizedPairMax
    rw [Finset.sup'_le_iff]
    rintro ⟨j,k⟩ _
    apply (div_le_iff₀ (hs j k)).mpr
    exact (hv x j k).trans_eq (by unfold pairScale; ring)
  have h3 (x) : 0 ≤ Z x :=
    (div_nonneg (abs_nonneg _) (hs _ _).le).trans (h1 x (⟨0,hp⟩,true) (⟨0,hp⟩,true))
  have hc : Continuous Z := by
    unfold Z normalizedPairMax
    exact Continuous.finset_sup'_apply _ (f:=fun q : Face p × Face p => fun x =>
      |facePair q.1 q.2 x| / pairScale A δ q.1 q.2)
      (fun q _ => (facePair_cont _ _).abs.div_const _)
  have hi' := hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (h3 x)).le.trans (h2 x))
  refine ⟨hc,h3,hi',(integral_mono hi' hi h2).trans he,?_⟩
  intro x j k
  exact ((div_le_iff₀ (hs j k)).mp (h1 x j k)).trans_eq (by unfold pairScale; ring)

end SharpV9
