import SharpV9.Pair

/-! Only the part of the Bernstein envelope proportional to the
standard deviation needs the weighted ridge inequality. The rest
is controlled by the total face density. -/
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

def smoothRidge (A : Matrix (Fin p) (Fin p) ℝ) (ℓ t : ℝ) (y : Faces p) :=
  (∑ i, ∑ j, (1-corr A i j) * Real.sqrt (1+corr A i j) * pairD ℓ (noise A t) y i j)/2

theorem pairDrift_bound (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : ∀ i, corr A i i = 1) {ℓ : ℝ} (hl : 0 < ℓ) (t : ℝ) (y v : Faces p)
    {U W : ℝ} (hW : 0 ≤ W)
    (hv : ∀ i j, |v i+v j| ≤ U * Real.sqrt (1+corr A i j) + W) :
    |pairDrift A ℓ t y v| ≤ U * smoothRidge A ℓ t y + W * (totalDensity ℓ (noise A t) y * (3/ℓ)) := by
  let R := pairD ℓ (noise A t) y
  let g (i j : Face p) := (1-corr A i j) * Real.sqrt (1+corr A i j) * R i j
  have hb (i j : Face p) :
      |(v i+v j)*((1-corr A i j)*R i j)| ≤ U*g i j + 2*W*R i j := by
    have hr : 0 ≤ R i j := pairD_nonneg hl _ _ _ _
    obtain ⟨h1,h2⟩ := corr_bounds A hA i j
    have hw := mul_nonneg (sub_nonneg.mpr h2) hr
    rw [abs_mul,abs_of_nonneg hw]
    apply (mul_le_mul_of_nonneg_right (hv i j) hw).trans
    unfold g
    linarith only [mul_nonneg (show 0 ≤ 1+corr A i j by linarith only [h1]) (mul_nonneg hW hr)]
  have hh : |∑ i, ∑ j, (v i+v j)*((1-corr A i j)*R i j)| ≤
      U*(∑ i, ∑ j, g i j) + 2*W*(∑ i, ∑ j, R i j) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hb i j))
  unfold pairDrift
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans
  have he : (∑ i, ∑ j, R i j) ≤ totalDensity ℓ (noise A t) y * (3/ℓ) :=
    pairD_total hl (noise A t) y
  change _ ≤ U*((∑ i, ∑ j, g i j)/2) + _
  linarith only [mul_le_mul_of_nonneg_left he hW]

end SharpV9
