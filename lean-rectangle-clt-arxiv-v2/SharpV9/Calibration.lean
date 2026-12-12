import SharpV9.Path
/-! Specialize the v1 bounds to h ≥ δ, r=p. No lower spectral bound appears. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem face_powers {p : ℝ} (hp : 1 ≤ p) :
    2 ≤ (2*p)^3 ∧ (2*p)*p ≤ (2*p)^3 ∧ (2*p)^2 * Real.sqrt p ≤ (2*p)^3 := by
  have hp0 : 0 ≤ p := by linarith
  have hs : Real.sqrt p ≤ p := by nlinarith [Real.sq_sqrt hp0, Real.sqrt_nonneg p]
  have hp2 : 1 ≤ p^2 := by nlinarith
  have hp3 : p^2 ≤ p^3 := by nlinarith [mul_le_mul_of_nonneg_left hp hp0, mul_le_mul_of_nonneg_left hp (sq_nonneg p)]
  refine ⟨by linarith, by linarith, ?_⟩
  calc
    _ ≤ (2*p)^2*(2*p) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

/-- Convert the G.8 coefficients, including the shift of the time variable. -/
theorem complementary {h δ L κ p C t v : ℝ}
    (hd : 0 < δ) (hh : δ ≤ h) (hL : 1 ≤ L) (hk : 1 ≤ κ) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (ht : 0 < t) (hv : t ≤ v) :
    let K := C * δ * (L * κ)
    let w := (2*p)^3
    C * (((2*p)*p*δ^2)/(v*Real.sqrt v) + ((2*p)^2*Real.sqrt p*δ^2/h)/Real.sqrt v)
      ≤ K*(h*w)/(t*Real.sqrt t) + K*w/Real.sqrt t := by
  intro K w
  have hh0 := hd.trans_le hh
  have hp0 : 0 < p := by linarith
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hδ : δ^2 ≤ δ*h := by nlinarith
  have hscale : C*δ ≤ K :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hL hk)
  have hm := face_powers hp
  have hs : C*((2*p)*p*δ^2) ≤ K*(h*w) := by
    calc
      _ ≤ C * (w*(δ*h)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hm.2.1 hδ (sq_nonneg _) hw) hC
      _ = (C*δ)*(h*w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
  have hf : C*((2*p)^2*Real.sqrt p*δ^2/h) ≤ K*w := by
    calc
      _ ≤ C*(w*(δ*h)/h) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul hm.2.2 hδ (sq_nonneg _) hw) hh0.le) hC
      _ = (C*δ)*w := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale hw
  have hk0 : 0 ≤ K := (show 0 ≤ C*δ by positivity).trans hscale
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  exact add_le_add
    (div_le_div₀ (by positivity) hs (by positivity)
      (mul_le_mul hv (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (ht.le.trans hv)))
    (div_le_div₀ (by positivity) hf (by positivity) (Real.sqrt_le_sqrt hv))

theorem join_of_derivative_bounds {h δ L κ p C ε E : ℝ} {P D : ℝ → ℝ}
    (hd : 0 < δ) (hh : δ ≤ h) (hL : 1 ≤ L) (hk : 1 ≤ κ) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hc : ContinuousOn P (Icc 0 1))
    (hdiff : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (D t) t)
    (bounds : ∀ t ∈ Ioo (0:ℝ) 1,
      |D t| ≤ C*δ*(L*κ) + C*(δ^2*κ*L/h/(t+ε)) ∧
      |D t| ≤ C*δ*(L*κ) + C*(((2*p)*p*δ^2)/((t+ε)*Real.sqrt (t+ε)) +
        ((2*p)^2*Real.sqrt p*δ^2/h)/Real.sqrt (t+ε)))
    (outer : OuterIncrements P h ((2*p)^3) E) :
    |P 1 - P 0| ≤ 2*E + 8*(C*δ*(L*κ)) := by
  have hL' : 0 < L := by linarith
  have hk' : 0 < κ := by linarith
  have hh' := hd.trans_le hh
  refine join hh' (face_powers hp).1 (by positivity) hc hdiff ?_ ?_ outer
  · intro t ht
    exact (bounds t ht).2.trans (add_le_add le_rfl
      (complementary hd hh hL hk hp hC ht.1 (le_add_of_nonneg_right he)))
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : δ^2*κ*L/h/(t+ε) ≤ 2*(δ*(L*κ)) := by
      rw [div_le_iff₀ (by positivity : 0 < t+ε), div_le_iff₀ hh']
      have h2 : δ ≤ 2*(t+ε)*h := by nlinarith [ht.1, mul_nonneg he hh'.le]
      nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ*κ*L by positivity)]
    exact (bounds t ⟨ht0,ht.2⟩).1.trans (by
      linarith only [mul_le_mul_of_nonneg_left h1 hC])
end SharpV9
