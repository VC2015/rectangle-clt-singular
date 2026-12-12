import SharpV9.Path
/-! V9, Proposition H.1. The closing argument is separate from constructing
the entropy perturbations of the actual dropout process. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- One sign of (H.7)--(H.10) after averaging. Q approximates the target
at the two endpoints. α = O(δ), d = d₀ℓ/4, i is the dissipative trace and
k the curvature error. R absorbs the regularization and drift terms of H.8. -/
def Damped (P : ℝ → ℝ) (b c E : ℝ) : Prop :=
  ∃ (Q D i k R : ℝ → ℝ) (α d M : ℝ),
    0 ≤ α ∧ α*M ≤ d ∧ ContinuousOn Q (Icc b c) ∧
    |Q b - P b| ≤ E ∧ |Q c - P c| ≤ E ∧
    (∀ t ∈ Ioo b c, HasDerivAt Q (D t) t ∧ 0 ≤ i t ∧
      D t ≤ -d*i t + α*k t ∧ k t ≤ M*i t + R t) ∧
    IntegrableOn (fun t => α*R t) (Icc b c) volume ∧
    (∫ t in b..c, α*R t) ≤ E

/-- H.7 and H.8 absorb the trace. The open-interval derivative condition
allows b = 0 and an integrable singularity at the left endpoint. -/
theorem Damped.increment {P : ℝ → ℝ} {b c E : ℝ}
    (h : Damped P b c E) (hbc : b ≤ c) : P c - P b ≤ 3*E := by
  obtain ⟨Q,D,i,k,R,α,d,M,hα,habs,hQ,hb,hc,hd,hi,he⟩ := h
  have hbound (t : ℝ) (ht : t ∈ Ioo b c) : D t ≤ α*R t := by
    obtain ⟨_,hn,h1,h2⟩ := hd t ht
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hα, mul_le_mul_of_nonneg_right habs hn]
  have hgap := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hbc hQ
    (fun t ht => (hd t ht).1.hasDerivWithinAt) hi hbound
  linarith only [hgap, he, (abs_le.mp hb).2, (abs_le.mp hc).1]

def SignedComparisons (P : ℝ → ℝ) (h w E : ℝ) : Prop :=
  ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ 1/2 →
    (c ≤ (h*w)^2 ∨ (1/w)^2 ≤ b) →
      Damped P b c E ∧ Damped (fun t => -P t) b c E

theorem SignedComparisons.outer {P : ℝ → ℝ} {h w E : ℝ}
    (hs : SignedComparisons P h w E) : OuterIncrements P h w (3*E) := by
  intro b c hb hbc hc br
  obtain ⟨pos, neg⟩ := hs b c hb hbc hc br
  exact abs_le.mpr ⟨by linarith only [neg.increment hbc], pos.increment hbc⟩

/-- The closed lower endpoint survives even for atomic summands. -/
theorem shell_inclusion {u : ℝ} (hu : 0 < u) : Icc 0 u ⊆ Ioc (-u) u :=
  fun _ h => ⟨(neg_neg_of_pos hu).trans_le h.1, h.2⟩

/-- From (H.1) and the deterministic bound on shift lengths to (H.9). -/
theorem remove_floor {p w B δ C κ : ℝ}
    (hw : 0 < w) (hB : 0 < B) (hd : δ ≤ B) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hk : 0 ≤ κ)
    (hs : p ≤ min 1 (2*w/B) * (C*κ*(w + 2*C*B + δ))) :
    p ≤ (4+4*C)*C*κ*w := by
  apply hs.trans
  have hn : 0 ≤ C*κ*(w + 2*C*B + δ) := by positivity
  rcases le_total w B with hwB|hBw
  · calc
      _ ≤ (2*w/B) * (C*κ*((2+2*C)*B)) :=
        mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left
          (by linarith) (by positivity)) hn (by positivity)
      _ = _ := by field_simp; ring
  · calc
      _ ≤ 1 * (C*κ*((4+4*C)*w)) :=
        mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left
          (by nlinarith [mul_le_mul_of_nonneg_left hBw hC]) (by positivity)) hn zero_le_one
      _ = _ := by ring

/-- The calibration cancels the heat term after integrating the two
mask contributions. The inputs are derivatives of ϖ and γ. -/
theorem kernel_mass {γ ϖ dγ dϖ : ℝ}
    (h : dϖ * γ^2 + 2*ϖ*dγ*γ = -1) :
    (∫ v in (0:ℝ)..1, (dϖ * γ^2 * (1-v) + ϖ*dγ*γ)) = -1/2 := by
  rw [intervalIntegral.integral_add
      (by exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id, smul_eq_mul, smul_eq_mul]
  linarith

theorem calibrated_kernel {t : ℝ} (ht : 0 ≤ t) :
    (∫ v in (0:ℝ)..1, ((t-3)/(1+t)^3 * (1+t)^2 * (1-v) +
      (1-t)/(1+t)^2*1*(1+t))) = -1/2 := by
  apply kernel_mass
  have h : 0 < 1+t := by linarith
  field_simp
  ring
end SharpV9
