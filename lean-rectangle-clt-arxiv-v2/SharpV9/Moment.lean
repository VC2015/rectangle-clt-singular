import SharpV9.Tilt

/-! We bound the tilted first moment by completing the square and
using two fixed Gaussian translates. The cutoff N may depend on the
dimension, but is independent of the score and the time. -/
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

theorem split_square (x b : ℝ) {N : ℝ} (hN : 0 < N) :
    2*b*x - b^2 ≤ N + (24/N)*(Real.exp (1*x) + Real.exp (-1*x)) := by
  have he : x^4 ≤ 24 * (Real.exp (1*x) + Real.exp (-1*x)) := by
    have hh := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 4
    norm_num [Nat.factorial] at hh
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hh
      rw [one_mul]
      linarith only [hh,Real.exp_pos (-1*x)]
    · rw [abs_of_neg (lt_of_not_ge hx)] at hh
      rw [neg_one_mul]
      linarith only [hh,Real.exp_pos (1*x)]
  apply le_trans (b:=x^2)
  · linarith only [sq_nonneg (x-b)]
  rw [←sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hN]
  linarith only [he,sq_nonneg (x^2-N),mul_nonneg hN.le (sq_nonneg x)]

theorem moment_from_linear {w a L : ℝ} (hw : 0 < w)
    (h : ∀ b : ℝ, 2*b*a - b^2*w ≤ L) : a^2 ≤ w*L := by
  have hh : 2*(a/w)*a - (a/w)^2*w = a^2/w := by field_simp; ring
  have h' := h (a/w)
  rw [hh,div_le_iff₀ hw,mul_comm] at h'
  exact h'

theorem tilted_moment (A : Matrix (Fin p) (Fin p) ℝ) {t ℓ τ N : ℝ}
    (hl : 0 < ℓ) (ha : Admissible ℓ 1 τ (noise A t)) (hN : 0 < N)
    (y : Faces p) (i : Face p) (j : Fin p) :
    let w := faceDensity ℓ (noise A t) y i
    (∫ z, z j * gaussWeight A t ℓ y i z ∂standardGaussian p)^2 ≤
      w*(N*w + (24/N)*(8*Real.exp (1/2)*(2*(p:ℝ))^3)) := by
  intro w
  let g := gaussWeight A t ℓ y i
  have hm : Measurable g := ((weight_continuous ℓ i).comp (scoreNoise_cont A t y)).measurable
  have hb (z) : ‖g z‖ ≤ 1/ℓ := by
    rw [Real.norm_eq_abs]
    exact (abs_of_pos (weight_bounds hl (scoreNoise A t y z) i).1).le.trans
      (weight_bounds hl _ _).2
  have hi : Integrable g (standardGaussian p) :=
    (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hj : Integrable (fun z => z j * g z) (standardGaussian p) := by
    simpa only [mul_comm] using (standardGaussian_integrable_coordinate p j).bdd_mul
      hm.aestronglyMeasurable ⟨1/ℓ,hb⟩
  obtain ⟨hp,hep⟩ := gaussWeight_exp A hl ha y i j 1
  obtain ⟨hn,hen⟩ := gaussWeight_exp A hl ha y i j (-1)
  have hsum : Integrable (fun z =>
      Real.exp (1*z j)*gaussWeight A t ℓ y i z + Real.exp (-1*z j)*gaussWeight A t ℓ y i z)
      (standardGaussian p) := hp.add hn
  have he := add_le_add hep hen
  norm_num only [one_pow,neg_sq] at he
  apply moment_from_linear (density_strict (noise A t) hl y i)
  intro b
  have hbnd := integral_mono ((hj.const_mul (2*b)).sub (hi.const_mul (b^2)))
    ((hi.const_mul N).add (hsum.const_mul (24/N))) (fun z => by
      have h := mul_le_mul_of_nonneg_right (split_square (z j) b hN)
        (show 0 ≤ g z from (weight_bounds hl _ i).1.le)
      change 2*b*(z j*g z)-b^2*g z ≤ N*g z +
        (24/N)*(Real.exp (1*z j)*g z + Real.exp (-1*z j)*g z)
      linarith only [h])
  simp only [Pi.sub_apply,Pi.add_apply] at hbnd
  rw [integral_sub (hj.const_mul _) (hi.const_mul _),
    integral_add (hi.const_mul _) (hsum.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hp hn] at hbnd
  have hw : (∫ z, g z ∂standardGaussian p) = w := gaussWeight_integral A t ℓ y i
  rw [hw] at hbnd
  apply hbnd.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact he.trans (le_of_eq (by ring))

end SharpV9
