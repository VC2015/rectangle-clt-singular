import SharpV9.Ratio
import RectangleCLT.GaussianMarginalCoupling
import RectangleCLT.GaussianHeat

/-! We dominate a single face by a scalar logistic density.
Duplicating that scalar with offset ℓ log 2 lets us reuse the
window estimate with just two identical coordinates. -/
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

def signs (x : Vector p) : Faces p := fun i => normalDot i x

theorem signs_continuous : Continuous (signs (p:=p)) := by
  apply _root_.continuous_pi
  exact fun i => continuous_normalDot i

def noise (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : Measure (Faces p) :=
  (gaussianLaw (interpolatedGaussianFactor A t)).map signs

instance noise_prob (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    IsProbabilityMeasure (noise A t) :=
  isProbabilityMeasure_map signs_continuous.measurable.aemeasurable

def duplicate (s : ℝ) : Faces 1 := fun _ => s

theorem duplicate_continuous : Continuous duplicate :=
  _root_.continuous_pi fun _ => continuous_id

theorem duplicate_logistic {ℓ : ℝ} (hl : 0 < ℓ) (v : ℝ) :
    logistic ℓ (duplicate (v-ℓ*Real.log 2)) = 1 / (1+Real.exp (v/ℓ)) := by
  have e : (v-ℓ*Real.log 2)/ℓ = v/ℓ - Real.log 2 := by field_simp
  simp only [logistic,mass,duplicate,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,e,Real.exp_sub,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  push_cast
  congr 2
  ring

theorem weight_le_duplicate {ℓ : ℝ} (hl : 0 < ℓ) (x : Faces p) (i : Face p) :
    weight ℓ x i ≤ rateSum ℓ (duplicate (x i-ℓ*Real.log 2)) := by
  have e : logistic ℓ x ≤ 1 / (1+Real.exp (x i/ℓ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    unfold mass
    exact add_le_add_left (Finset.single_le_sum
      (f:=fun j => Real.exp (x j/ℓ)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)) _
  rw [rateSum,duplicate_logistic hl,weight]
  apply div_le_div_of_nonneg_right _ hl.le
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (logistic_bounds ℓ x).1.le e 2) (Real.exp_pos _).le).trans
  have hpos : 0 < 1+Real.exp (x i/ℓ) := by positivity
  exact le_of_eq (by field_simp; ring)

theorem signed_strip (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1)
    (i : Face p) {r : ℝ} (hr : 0 < r) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    (gaussianLaw A).real {x | a ≤ r * normalDot i x ∧ r * normalDot i x ≤ a+w}
      ≤ (1/r)*w := by
  cases hi : i.2
  · apply le_trans _ ((gaussianLaw_coordinate_strip_le A hA i.1 (-(a+w)/r) (-a/r)
      (by gcongr; linarith)).trans (show -a/r - -(a+w)/r ≤ (1/r)*w by
        exact le_of_eq (by ring)))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    simp only [mem_setOf_eq,normalDot,hi,Bool.false_eq_true,ite_false] at hx
    exact ⟨(div_le_iff₀ hr).mpr (by linarith [hx.2]),(le_div_iff₀ hr).mpr (by linarith [hx.1])⟩
  · apply le_trans _ ((gaussianLaw_coordinate_strip_le A hA i.1 (a/r) ((a+w)/r)
      (by gcongr; linarith)).trans (show (a+w)/r - a/r ≤ (1/r)*w by
        exact le_of_eq (by ring)))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    simp only [mem_setOf_eq,normalDot,hi,ite_true] at hx
    exact ⟨(div_le_iff₀ hr).mpr (by linarith [hx.1]),(le_div_iff₀ hr).mpr (by linarith [hx.2])⟩

def scalarNoise (i : Face p) (r : ℝ) (x : Vector p) :=
  duplicate (r * normalDot i x)

theorem scalar_continuous (i : Face p) (r : ℝ) : Continuous (scalarNoise i r) :=
  duplicate_continuous.comp (continuous_const.mul (continuous_normalDot i))

theorem scalar_window (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) (i : Face p) {r : ℝ} (hr : 0 < r) :
    WindowBound ((gaussianLaw A).map (scalarNoise i r)) (1/r) := by
  intro a w hw
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  rw [Measure.real,Measure.map_apply (scalar_continuous i r).measurable (window_measurable a w)]
  apply le_trans _ (signed_strip A hA i hr (a j) hw)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  obtain ⟨hu,k,hk⟩ := hx
  have h := hu j
  change r * normalDot i x - a j ≤ w at h
  change 0 ≤ r * normalDot i x - a k at hk
  exact ⟨by linarith [hj k (Finset.mem_univ _) ],by linarith⟩

theorem faceDensity_scaled (A : Matrix (Fin p) (Fin p) ℝ)
    (t ℓ : ℝ) (x : Faces p) (i : Face p) :
    faceDensity ℓ (noise A t) x i =
      ∫ z, weight ℓ (x + signs (Real.sqrt t • z)) i ∂gaussianLaw A := by
  let g := fun z => weight ℓ (x + signs z) i
  have hm : Measurable g := ((weight_continuous ℓ i).comp
    (continuous_const.add signs_continuous)).measurable
  rw [faceDensity,noise,integral_map (f:=fun z => weight ℓ (x+z) i) signs_continuous.measurable.aemeasurable
    ((weight_continuous ℓ i).comp (continuous_const.add continuous_id)).aestronglyMeasurable]
  exact (integral_gaussianLaw_smul A (Real.sqrt t) g hm).symm

theorem faceDensity_gaussian (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ j, (A*A.transpose) j j = 1) {t ℓ : ℝ} (ht : 0 < t) (hl : 0 < ℓ)
    (x : Faces p) (i : Face p) :
    faceDensity ℓ (noise A t) x i ≤ (4*Real.log 2)*(1/Real.sqrt t) := by
  let r := Real.sqrt t
  let V := scalarNoise i r
  let ν := (gaussianLaw A).map V
  let u := duplicate (x i - ℓ * Real.log 2)
  have hV : Measurable V := (scalar_continuous i r).measurable
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hV.aemeasurable
  have hm : Measurable (fun y => rateSum ℓ (y+u)) :=
    ((rate_continuous ℓ).comp (continuous_id.add continuous_const)).measurable
  have hb := window_rate ν (scalar_window A hA i (Real.sqrt_pos.mpr ht)) hl u
  have hi := (integrable_map_measure hm.aestronglyMeasurable hV.aemeasurable).mp
    (rate_integrable ν hl u)
  rw [faceDensity_scaled]
  unfold ν at hb
  rw [integral_map hV.aemeasurable hm.aestronglyMeasurable] at hb
  have hw (z : Vector p) :
      weight ℓ (x + signs (r • z)) i ≤ rateSum ℓ (V z+u) := by
    have he : V z+u = duplicate ((x + signs (r • z)) i - ℓ * Real.log 2) := by
      funext k
      cases hh : i.2 <;> simp [V,u,scalarNoise,duplicate,signs,normalDot,hh] <;> ring
    rw [he]
    exact weight_le_duplicate hl _ _
  have ha : Integrable (fun z : Vector p => weight ℓ (x + signs (r • z)) i) (gaussianLaw A) := by
    apply hi.mono'
    · have hc : Continuous (fun z : Vector p => weight ℓ (x + signs (r • z)) i) :=
        (weight_continuous ℓ i).comp (continuous_const.add
          (signs_continuous.comp (continuous_const.smul continuous_id)))
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_pos (weight_bounds hl _ _).1]
      exact hw z
  exact (integral_mono ha hi hw).trans hb
end SharpV9
