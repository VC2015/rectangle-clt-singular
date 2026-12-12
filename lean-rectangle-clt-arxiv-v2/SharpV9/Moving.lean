import SharpV9.HeatTime

/-! A mean value argument separates the time derivative from the
derivative along the moving scores. We only need continuity of the
spatial derivative in a fixed direction. -/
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

open Filter Topology Asymptotics Matrix

theorem unit_segment {g d : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (d u) u) (h : ℝ) :
    ∃ θ ∈ Icc (0:ℝ) 1, g h - g 0 = d (θ*h) * h := by
  have he (u : ℝ) : HasDerivAt (fun v => g (v*h)) (d (u*h)*h) u := by
    simpa only [one_mul,Function.comp_def] using
      (hg (u*h)).comp u ((hasDerivAt_id' u).mul_const h)
  obtain ⟨a,ha,he'⟩ := exists_hasDerivAt_eq_slope (fun v => g (v*h))
    (fun v => d (v*h)*h) zero_lt_one (fun u _ => (he u).continuousAt.continuousWithinAt)
    (fun u _ => he u)
  exact ⟨a,⟨ha.1.le,ha.2.le⟩,by simpa using he'.symm⟩

theorem moving_scalar {f d : ℝ → ℝ → ℝ} {t a : ℝ}
    (hd : ∀ r u, HasDerivAt (f r) (d r u) u)
    (hc : Continuous (fun r : ℝ × ℝ => d r.1 r.2))
    (ht : HasDerivAt (fun r => f r 0) a t) :
    HasDerivAt (fun r => f r (r-t)) (a + d t 0) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at ht ⊢
  simp only [add_sub_cancel_left,sub_self,smul_eq_mul] at ht ⊢
  have herr : (fun h => f (t+h) h - f (t+h) 0 - h * d t 0) =o[𝓝 (0:ℝ)] fun h => h := by
    apply isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=(t,0))) ε hε
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with h hh
    obtain ⟨θ,hθ,he⟩ := unit_segment (hd (t+h)) h
    have hh' : |h| < δ := by simpa [Metric.mem_ball,Real.dist_eq] using hh
    have hb : dist (t+h,θ*h) (t,(0:ℝ)) < δ := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,add_sub_cancel_left,sub_zero,
        abs_mul,abs_of_nonneg hθ.1]
      exact ⟨hh',(mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hh'⟩
    have he' : |d (t+h) (θ*h)-d t 0| < ε := by
      simpa only [Real.dist_eq] using hbound hb
    rw [he,mul_comm h,←sub_mul,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he'.le (abs_nonneg _)
  apply (ht.add herr).congr_left
  intro h
  ring

theorem moving_curve {F D : ℝ → Faces p → ℝ} {t a C : ℝ}
    {y : ℝ → Faces p} {v : Faces p} (hy : HasDerivAt y v t)
    (hd : ∀ r x u, HasDerivAt (fun s => F r (scoreLine x v s))
      (D r (scoreLine x v u)) u)
    (hc : Continuous (fun z : ℝ × Faces p => D z.1 z.2))
    (hb : ∀ r x z, ‖F r x - F r z‖ ≤ C*‖x-z‖)
    (ht : HasDerivAt (fun r => F r (y t)) a t) :
    HasDerivAt (fun r => F r (y r)) (a + D t (y t)) t := by
  have he : scoreLine (y t) v 0 = y t := by simp [scoreLine]
  have h0 : HasDerivAt (fun r => F r (scoreLine (y t) v 0)) a t := by rw [he]; exact ht
  have hl : Continuous (fun z : ℝ × ℝ => (z.1,scoreLine (y t) v z.2)) := by
    unfold scoreLine
    fun_prop
  have h := moving_scalar (f:=fun r s => F r (scoreLine (y t) v s))
    (d:=fun r s => D r (scoreLine (y t) v s)) (fun r => hd r (y t)) (hc.comp hl) h0
  simp only [he] at h
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h hy ⊢
  simp only [add_sub_cancel_left,sub_self,he] at h
  have herr : (fun u => F (t+u) (y (t+u)) - F (t+u) (scoreLine (y t) v u))
      =o[𝓝 (0:ℝ)] fun u => u := by
    apply IsBigO.trans_isLittleO _ hy
    apply isBigO_of_le' _ (c:=C)
    intro u
    rw [sub_sub]
    exact hb _ _ _
  apply (herr.add h).congr_left
  intro u
  abel

theorem moving_test (A : Matrix (Fin p) (Fin p) ℝ) {ℓ t : ℝ}
    (hl : 0 < ℓ) (ht : 0 < t) {y : ℝ → Faces p} {v : Faces p}
    (hy : HasDerivAt y v t) :
    HasDerivAt (fun r => test ℓ (noise A r) (y r))
      ((factor A*(factor A).transpose * faceHessian ℓ (noise A t) (y t)).trace/2 +
        gradValue ℓ (noise A t) (y t) v) t := by
  apply moving_curve (F:=fun r => test ℓ (noise A r)) (D:=fun r x => gradValue ℓ (noise A r) x v)
    hy (fun r x u => test_deriv _ hl x v u) _
    (fun r => line_Lipschitz _ (gradValue ℓ (noise A r))
      (test_deriv _ hl) (gradValue_bound _ hl)) (heat_time A hl ht _)
  unfold gradValue
  apply continuous_finset_sum
  intro i _
  exact (joint_density A hl i).mul continuous_const
end SharpV9
