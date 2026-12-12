import SharpV9.ScoreFourth
import SharpV9.BroadScalar

noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1 ProbabilityTheory FaceSmoother Matrix
open scoped BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}

theorem loss_fourth {w τ a b : ℝ} (hw : 0 < w) (ht : 0 < τ)
    (ha : 0 < a) (hb : 0 ≤ b) (v : Vector p)
    (he : w*(a*Real.sqrt (vectorNormSq v)/w)^4 ≤ (64*Real.exp 1)^2*b) :
    (∑ j, lossTerm w τ (v j)) ≤
      Real.sqrt τ * (64*Real.exp 1 * Real.sqrt b) / a^2 := by
  have hn : 0 ≤ vectorNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : Real.sqrt w * (a*Real.sqrt (vectorNormSq v)/w)^2 ≤
      64*Real.exp 1 * Real.sqrt b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hw.le,←pow_mul,mul_pow,Real.sq_sqrt hb]
    exact he
  have hs : τ*w/(w+τ) ≤ Real.sqrt τ * Real.sqrt w := by
    have hh : τ*w/(w+τ) ≤ min τ w := by
      apply le_min <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith
    apply hh.trans
    exact min_product ht.le hw.le (by positivity)
      (by rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hw.le])
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg τ)) (sq_nonneg _))
  apply le_trans _ (show τ*w/(w+τ)*(a*Real.sqrt (vectorNormSq v)/w)^2 / a^2 ≤ _ from
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (sq_nonneg _)).trans_eq
      (by ring))
  simp only [lossTerm,←Finset.sum_div,←Finset.mul_sum]
  rw [div_pow,mul_pow,Real.sq_sqrt hn]
  unfold vectorNormSq
  exact le_of_eq (by field_simp; ring)

def fourthFactor := 64*Real.exp 1*(256*Real.exp 1)
theorem fourthFactor_pos : 0 < fourthFactor := by unfold fourthFactor; positivity

theorem unified_face_loss (A : Matrix (Fin p) (Fin p) ℝ) (hA : ∀ i, corr A i i = 1)
    {t ℓ τ : ℝ} (ht : 0 < t) (hl : 0 < ℓ) (hτ : 0 < τ) (y : Faces p) (i : Face p) :
    let a := ℓ+Real.sqrt t
    (∑ j, lossTerm (faceDensity ℓ (noise A t) y i) τ
      ((faceHessian ℓ (noise A t) y * factor A) i j)) ≤
      (fourthFactor*Real.sqrt τ*t^(-(3/4:ℝ))) * oneFace (4*a) (y i) := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have hB := doubleFace_nn hl (Real.sqrt t) (y i)
  have hf := face_score_fourth A hA t hl y i
  apply (loss_fourth (density_strict _ hl _ _) hτ ha hB _ hf).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_double_bound hl (Real.sqrt_nonneg t) (y i))
      (by positivity : 0 ≤ 64*Real.exp 1)) (Real.sqrt_nonneg τ)) (sq_nonneg a)).trans
  have hr : Real.sqrt a / a^2 ≤ t^(-(3/4:ℝ)) := by
    have he : (Real.sqrt (Real.sqrt t))^3 = t^(3/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ht.le,←Real.rpow_mul_natCast ht.le]
      norm_num
    rw [Real.rpow_neg ht.le,←he,←one_div]
    have hh := Real.sqrt_le_sqrt (show Real.sqrt t ≤ a by unfold a; linarith)
    apply le_trans _ (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hh 3))
    exact le_of_eq (by
      rw [div_eq_div_iff (by positivity) (by positivity),←pow_succ',one_mul,
         show (Real.sqrt a)^4 = ((Real.sqrt a)^2)^2 by ring,Real.sq_sqrt ha.le])
  have hw := (oneFace_bounds (show 0 < 4*a by positivity) (y i)).1
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (mul_nonneg fourthFactor_pos.le (Real.sqrt_nonneg τ))) hw)
  unfold fourthFactor a
  exact le_of_eq (by ring)

end SharpV9
