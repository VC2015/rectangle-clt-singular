import RectangleCLTArxivV1.SupplementalGCapIntegration

/-! V9 §2.4. Derivative estimates on the middle and final intervals are
combined with *signed increments* on the two outer intervals of [0,1/2].
Only the latter are new inputs. The antiderivatives are from v1 Appendix G. -/
noncomputable section
namespace SharpV9
open MeasureTheory Set RectangleCLTArxivV1
open scoped Interval
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The scalar conclusion of V9 Proposition H.1. Here w = (2p)^3. -/
def OuterIncrements (P : ℝ → ℝ) (h w E : ℝ) : Prop :=
  ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ 1/2 →
    (c ≤ (h*w)^2 ∨ (1/w)^2 ≤ b) → |P c - P b| ≤ E

/-- One-sided FTC in each direction avoids an integrability assumption on D. -/
theorem increment {P D F : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hc : ContinuousOn P (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (D t) t)
    (hf : ContinuousOn F (Icc a b))
    (bound : ∀ t ∈ Ioo a b, |D t| ≤ F t) :
    |P b - P a| ≤ ∫ t in a..b, F t := by
  have h := hc.mono (Icc_subset_Icc ha hb)
  have h' (t : ℝ) (ht : t ∈ Ioo a b) :=
    hd t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  have hi := hf.integrableOn_compact (μ := volume) isCompact_Icc
  have p := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab h
    (fun t ht => (h' t ht).hasDerivWithinAt) hi
    (fun t ht => (le_abs_self _).trans (bound t ht))
  have n := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab h.neg
    (fun t ht => (h' t ht).neg.hasDerivWithinAt) hi
    (fun t ht => (neg_le_abs _).trans (bound t ht))
  exact abs_le.2 ⟨by linarith, p⟩

theorem middle {P D : ℝ → ℝ} {h w K : ℝ}
    (hh : 0 < h) (hw : 0 < w) (hK : 0 ≤ K)
    (hab : (h*w)^2 ≤ (1/w)^2) (hb : (1/w)^2 ≤ 1)
    (hc : ContinuousOn P (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (D t) t)
    (bound : ∀ t ∈ Ioo (0:ℝ) 1,
      |D t| ≤ K + (K*(h*w)/(t*Real.sqrt t) + K*w/Real.sqrt t)) :
    |P ((1/w)^2) - P ((h*w)^2)| ≤ 5*K := by
  let a := (h*w)^2
  let b := (1/w)^2
  have ha : 0 < a := sq_pos_of_pos (mul_pos hh hw)
  have hs := cap_const_inv_mul_sqrt_continuousOn (b:=b) ha (K*(h*w))
  have hp := cap_const_inv_sqrt_continuousOn (b:=b) ha (K*w)
  have hf := (continuousOn_const (c:=K)).add (hs.add hp)
  have hi := increment ha.le hab hb hc hd hf
    (fun t ht => bound t ⟨ha.trans ht.1, ht.2.trans_le hb⟩)
  rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hs.add hp).intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_add (hs.intervalIntegrable_of_Icc hab)
        (hp.intervalIntegrable_of_Icc hab),
      cap_integral_const_inv_mul_sqrt ha hab, cap_integral_const_inv_sqrt ha hab,
      intervalIntegral.integral_const, smul_eq_mul] at hi
  have hsa : Real.sqrt a = h*w := Real.sqrt_sq (mul_pos hh hw).le
  have hsb : Real.sqrt b = 1/w := Real.sqrt_sq (by positivity)
  have h1 : (b-a)*K ≤ K := mul_le_of_le_one_left hK (by change b ≤ 1 at hb; linarith)
  have h2 : K*(h*w)*(2/Real.sqrt a - 2/Real.sqrt b) ≤ 2*K := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ 2/Real.sqrt b))
      (by positivity : 0 ≤ K*(h*w))) ?_
    rw [hsa]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hh hw)]
    exact le_of_eq (by ring)
  have h3 : K*w*(2*(Real.sqrt b - Real.sqrt a)) ≤ 2*K := by
    rw [hsb]
    have ht : K*w*(2*(1/w)) = 2*K := by field_simp; ring
    nlinarith only [ht, mul_nonneg (mul_nonneg hK hw.le) (Real.sqrt_nonneg a)]
  apply hi.trans
  exact (add_le_add h1 (add_le_add h2 h3)).trans (by linarith)

/-- Covers overlapping, coincident and disjoint time windows, including h²m⁶ > 1. -/
theorem join {P D : ℝ → ℝ} {h w E K : ℝ} (hh : 0 < h) (hw : 2 ≤ w) (hK : 0 ≤ K)
    (hc : ContinuousOn P (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (D t) t)
    (hm : ∀ t ∈ Ioo (0:ℝ) 1,
      |D t| ≤ K + (K*(h*w)/(t*Real.sqrt t) + K*w/Real.sqrt t))
    (hl : ∀ t ∈ Ioo (1/2:ℝ) 1, |D t| ≤ 3*K)
    (outer : OuterIncrements P h w E) :
    |P 1 - P 0| ≤ 2*E + 8*K := by
  have hw' : 0 < w := by linarith
  have hb : (1/w)^2 ≤ 1/2 := by
    have h : 1/w ≤ 1/2 := (div_le_iff₀ hw').2 (by linarith)
    nlinarith [one_div_pos.mpr hw']
  have h0 := sq_nonneg (1/w)
  have hlate := increment (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)
    le_rfl hc hd (continuousOn_const (c:=3*K)) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlate
  have hright := outer _ (1/2) h0 hb le_rfl (Or.inr le_rfl)
  have hleft : |P ((1/w)^2) - P 0| ≤ E + 5*K := by
    by_cases hsplit : (h*w)^2 ≤ (1/w)^2
    · have hmid := middle hh hw' hK hsplit (by linarith) hc hd hm
      have he := outer 0 _ le_rfl (sq_nonneg (h*w)) (hsplit.trans hb) (Or.inl le_rfl)
      linarith only [abs_sub_le (P ((1/w)^2)) (P ((h*w)^2)) (P 0),hmid,he]
    · have he := outer 0 _ le_rfl h0 hb (Or.inl (le_of_not_ge hsplit))
      linarith
  linarith only [abs_sub_le (P 1) (P (1/2)) (P 0),
    abs_sub_le (P (1/2)) (P ((1/w)^2)) (P 0), hleft, hright, hlate, hK]

end SharpV9
