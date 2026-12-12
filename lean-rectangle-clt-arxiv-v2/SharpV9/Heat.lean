import SharpV9.Resolvent
import SharpV9.Entropy

/-! V9 H.1, Steps 4 and 5. Exact heat defect and its sign, followed by the
calibrated Taylor comparison. The differentiability inputs are kept explicit. -/
noncomputable section
namespace SharpV9
open Matrix MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

omit [DecidableEq ι] in
theorem trace_factor (R : Matrix ι (Fin r) ℝ)
    (H M : Matrix ι ι ℝ) (hH : H.IsSymm) :
    (R*R.transpose*(H*M*H)).trace = ((H*R).transpose * M * (H*R)).trace := by
  rw [Matrix.transpose_mul,hH.eq,Matrix.mul_assoc R R.transpose,Matrix.trace_mul_comm R]
  simp only [Matrix.mul_assoc]

theorem hessian_shift (P H M J : Matrix ι ι ℝ) (l : ℝ)
    (hinv : M*(P-l • H)=1) (hj : (P-l • H)*J=P) :
    H*J = H + l • (H*M*H) := by
  have h : J = M*P := by
    calc
      J = M*(P-l • H)*J := by rw [hinv,one_mul]
      _ = M*P := by rw [Matrix.mul_assoc,hj]
  rw [Matrix.mul_sub, Matrix.mul_smul] at hinv
  rw [h,eq_add_of_sub_eq hinv, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]

theorem heat_defect (Ω P H M J : Matrix ι ι ℝ) (l dt : ℝ)
    (hinv : M*(P-l • H)=1) (hj : (P-l • H)*J=P)
    (ht : dt = (Ω*H).trace/2) :
    dt - (Ω*(H*J)).trace/2 = -l/2 * (Ω*(H*M*H)).trace := by
  rw [ht,hessian_shift P H M J l hinv hj, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul, smul_eq_mul]
  ring

theorem trace_damping (R : Matrix ι (Fin r) ℝ) (d : ι → ℝ)
    (H M N : Matrix ι ι ℝ) (l : ℝ)
    (hH : H.IsSymm) (hr : ∀ i, ∑ j, |l * H i j| ≤ d i/3)
    (hM : (diagonal d - l • H)*M = 1) (hN : diagonal d*N = 1) :
    0 ≤ (R*R.transpose*(H*N*H)).trace ∧
    (R*R.transpose*(H*N*H)).trace/2 ≤ (R*R.transpose*(H*M*H)).trace ∧
    (R*R.transpose*(H*M*H)).trace ≤ 2*(R*R.transpose*(H*N*H)).trace := by
  rw [trace_factor R H N hH,trace_factor R H M hH]
  have hs : (l • H).IsSymm := by
    change (l • H).transpose = l • H
    rw [Matrix.transpose_smul, hH.eq]
  exact trace_compare d (l • H) M N (H*R) hs hr hM hN

theorem signed_heat (R : Matrix ι (Fin r) ℝ) (d : ι → ℝ)
    (H M N J : Matrix ι ι ℝ) (l dt s : ℝ)
    (hH : H.IsSymm) (hr : ∀ i, ∑ j, |l * H i j| ≤ d i/3)
    (hM : (diagonal d - l • H)*M = 1) (hN : diagonal d*N = 1)
    (hinv : M*(diagonal d-l • H)=1) (hj : (diagonal d-l • H)*J=diagonal d)
    (ht : dt = (R*R.transpose*H).trace/2) (hs : s*l = |l|) :
    s * (dt - (R*R.transpose*(H*J)).trace/2) ≤
      -|l|/4 * (R*R.transpose*(H*N*H)).trace := by
  rw [heat_defect _ _ H M J l dt hinv hj ht]
  have hh := (trace_damping R d H M N l hH hr hM hN).2.1
  have hz := mul_le_mul_of_nonneg_left hh (abs_nonneg l)
  rw [← hs] at hz ⊢
  linarith only [hz]

/-- The actual calibrated kernel is bounded by four on the required time interval. -/
def kernel (t v : ℝ) : ℝ :=
  (t-3)/(1+t)^3 * (1+t)^2 * (1-v) + (1-t)/(1+t)^2*1*(1+t)

theorem kernel_bound {t v : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (hv : v ∈ Icc (0:ℝ) 1) :
    |kernel t v| ≤ 4 := by
  have he : 0 < 1+t := by linarith [ht.1]
  have hw : kernel t v = ((t-3)*(1-v)+(1-t))/(1+t) := by
    unfold kernel
    field_simp
    ring
  rw [hw,abs_div,abs_of_pos he,div_le_iff₀ he]
  apply abs_le.mpr
  constructor <;> nlinarith [ht.1,ht.2,hv.1,hv.2]

theorem kernel_integrable (t : ℝ) : IntervalIntegrable (kernel t) volume 0 1 := by
  have hc : Continuous (kernel t) := by unfold kernel; fun_prop
  exact hc.intervalIntegrable 0 1

theorem taylor_error {t a b : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (F : ℝ → ℝ) (hi : IntervalIntegrable F volume 0 1)
    (hf : ∀ v ∈ Icc (0:ℝ) 1, |F v - a| ≤ b) :
    |(∫ v in (0:ℝ)..1, kernel t v * F v) + a/2| ≤ 4*b := by
  have hc : Continuous (kernel t) := by unfold kernel; fun_prop
  have h1 := hi.continuousOn_mul hc.continuousOn
  have h2 := (kernel_integrable t).mul_const a
  have he : (∫ v in (0:ℝ)..1, kernel t v * F v) + a/2 =
      ∫ v in (0:ℝ)..1, (kernel t v * F v - kernel t v * a) := by
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
      show (∫ v in (0:ℝ)..1, kernel t v) = -1/2 from calibrated_kernel ht.1]
    ring
  rw [he]
  have hm (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : |kernel t v * F v - kernel t v * a| ≤ 4*b := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (kernel_bound ht hv) (hf v hv) (abs_nonneg _) (by norm_num)
  have hb := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a:=(0:ℝ)) (b:=1)
    (f:=fun v => kernel t v * F v - kernel t v * a) zero_le_one
  apply hb.trans
  apply le_trans (intervalIntegral.integral_mono_on zero_le_one (h1.sub h2).abs
    intervalIntegrable_const hm)
  simp
end SharpV9
