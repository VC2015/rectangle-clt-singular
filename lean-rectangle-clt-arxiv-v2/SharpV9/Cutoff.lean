import RectangleCLTArxivV1.TransfersEnvelope

/-! V9, Appendix E. Adapted from the corresponding v1 conditional truncation
proofs with the sharper bounded estimate on the retained product law. -/
noncomputable section
namespace SharpV9.Poly
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def thresholdRate (n p : ℕ) (B T q : ℝ) : ℝ :=
  T / Real.sqrt (n : ℝ) * dimensionLog p ^ (3 / 2 : ℝ) +
    dimensionLog p * Real.sqrt (truncationVarianceBudget B T q) + polynomialEnvelopeV n p B q

def threshold (n p : ℕ) (B q : ℝ) : ℝ :=
  2 * B * ((n : ℝ) / (dimensionLog p)) ^ (1 / q)

theorem ratio {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (B q : ℝ) :
    polynomialEnvelopeV n p B q =
      B * dimensionLog p * ((dimensionLog p) / (n : ℝ)) ^ (1 / 2 - 1 / q) := by
  have hL : 0 < dimensionLog p := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  unfold polynomialEnvelopeV
  rw [Real.div_rpow hL.le hN.le,
    show (3 / 2 : ℝ) - 1 / q = 1 + (1 / 2 - 1 / q) by ring,
    Real.rpow_add hL, Real.rpow_one]
  ring

theorem threshold_ge {p n : ℕ} (hp : 1 ≤ p) (_hn : 1 ≤ n)
    {B q : ℝ} (hB : 0 ≤ B) (hq : 0 < q)
    (hlarge : dimensionLog p ≤ n) :
    2 * B ≤ threshold n p B q := by
  have hL : 0 < dimensionLog p := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hr : 1 ≤ (n : ℝ) / (dimensionLog p) :=
    (one_le_div hL).mpr hlarge
  have hpw := Real.one_le_rpow hr (one_div_nonneg.mpr hq.le)
  have hm := mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ 2 * B)
  simpa only [mul_one, threshold] using hm

theorem cutoff_first_term {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (B q : ℝ) :
    threshold n p B q / Real.sqrt (n : ℝ) *
      dimensionLog p ^ (3 / 2 : ℝ) =
        2 * polynomialEnvelopeV n p B q := by
  let N := (n : ℝ)
  let L := dimensionLog p
  let b := 1 / q
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hL : 0 < L := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hNp : N ^ (1 / 2 - b) * N ^ b = N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hLp : L ^ (3 / 2 - b) * L ^ b = L ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  change (2 * B * (N / L) ^ b) / Real.sqrt N * L ^ (3 / 2 : ℝ) =
    2 * (B * L ^ (3 / 2 - b) / N ^ (1 / 2 - b))
  rw [Real.div_rpow hN.le hL.le, Real.sqrt_eq_rpow]
  rw [← hLp, ← hNp]
  field_simp
  ring

theorem cutoff_covariance_term_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {B q : ℝ} (hB : 0 < B) (hq : 2 < q) :
    dimensionLog p * Real.sqrt
      (truncationVarianceBudget B (threshold n p B q) q) ≤
        polynomialEnvelopeV n p B q := by
  let N := (n : ℝ)
  let L := dimensionLog p
  let a := 1 / 2 - 1 / q
  let r := N / L
  let u := r ^ (1 / q)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hL : 0 < L := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hr : 0 < r := div_pos hN hL
  have hu : 0 < u := Real.rpow_pos_of_pos hr _
  have hpow : (2 * B * u) ^ (2 - q) ≤ (B * u) ^ (2 - q) :=
    Real.rpow_le_rpow_of_exponent_nonpos (mul_pos hB hu) (by nlinarith) (by linarith)
  have hv : truncationVarianceBudget B (threshold n p B q) q ≤
      (B * r ^ (-a)) ^ 2 := by
    have hb := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hB.le q)
    have he : B ^ q * (B * u) ^ (2 - q) = (B * r ^ (-a)) ^ 2 := by
      rw [Real.mul_rpow hB.le hu.le]
      calc
        _ = (B ^ q * B ^ (2 - q)) * u ^ (2 - q) := by ring
        _ = B ^ (2 : ℝ) * r ^ ((1 / q) * (2 - q)) := by
          rw [← Real.rpow_add hB]
          dsimp only [u]
          rw [← Real.rpow_mul hr.le]
          congr 2
          ring
        _ = B ^ (2 : ℝ) * r ^ ((-a) * 2) := by
          congr 2
          dsimp only [a]
          field_simp
          ring
        _ = _ := by rw [Real.rpow_mul hr.le, Real.rpow_two, Real.rpow_two, mul_pow]
    exact hb.trans_eq he
  have hs : Real.sqrt
      (truncationVarianceBudget B (threshold n p B q) q) ≤ B * r ^ (-a) := by
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hB.le (Real.rpow_nonneg hr.le _), hv⟩
  have he : polynomialEnvelopeV n p B q = L * (B * r ^ (-a)) := by
    rw [ratio hp hn]
    have hinv : (dimensionLog p) / (n : ℝ) = r⁻¹ := by
      dsimp only [r, N, L]
      rw [inv_div]
    rw [hinv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hs hL.le

theorem cutoff_threshold_rate_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {B q : ℝ} (hB : 0 < B) (hq : 2 < q) :
    thresholdRate n p B (threshold n p B q) q ≤
      4 * polynomialEnvelopeV n p B q := by
  unfold thresholdRate
  rw [cutoff_first_term hp hn]
  have hc := cutoff_covariance_term_le hp hn hB hq
  linarith

noncomputable def widthRate (n p : ℕ) (B q g : ℝ) : ℝ :=
  B * g * dimensionLog p ^ (1 - 1 / q) /
    (n : ℝ) ^ (1 / 2 - 1 / q)

def EnvelopeBound (q C : ℝ) : Prop :=
  ∀ (p n : ℕ), 1 ≤ p → 1 ≤ n → ∀ B : ℝ, 1 ≤ B →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vector p), PolynomialEnvelopeHypotheses μ X q B →
  ∀ (A : Matrix (Fin p) (Fin p) ℝ),
    A * A.transpose = covariance μ (Companion.normalizedObservationSum X) →
    Companion.rectangleDistance μ (Companion.normalizedObservationSum X) A ≤
      C * min 1 (widthRate n p B q (gaussianMaximumMean A))

theorem widthRate_nonneg {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {B g : ℝ} (hB : 0 ≤ B) (hg : 0 ≤ g) (q : ℝ) :
    0 ≤ widthRate n p B q g := by
  have hL : 0 ≤ dimensionLog p := le_trans (by norm_num) (log_exp_mul_nat_ge_one hp)
  have hell : 0 ≤ dimensionLog n := le_trans (by norm_num) (log_exp_mul_nat_ge_one hn)
  unfold widthRate
  positivity

theorem widthRate_eq {n p : ℕ} (hp : 1 ≤ p)
    (B q g : ℝ) :
    widthRate n p B q g =
      (g / Real.sqrt (dimensionLog p)) * polynomialEnvelopeV n p B q := by
  have hL : 0 < dimensionLog p := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hs : Real.sqrt (dimensionLog p) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  unfold widthRate polynomialEnvelopeV
  rw [show (3 / 2 : ℝ) - 1 / q = (1 - 1 / q) + 1 / 2 by ring,
    Real.rpow_add hL, ← Real.sqrt_eq_rpow]
  field_simp [hs]
  ring_nf
  simp only [mul_assoc, mul_inv_cancel₀ hs, mul_one]

end SharpV9.Poly
