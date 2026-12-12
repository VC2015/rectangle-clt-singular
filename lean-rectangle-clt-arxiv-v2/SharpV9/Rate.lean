import SharpV9.Calibration

noncomputable section
namespace SharpV9
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem smooth_cost {x I C D h δ κ L : ℝ}
    (hi : 0 ≤ I) (hc : 0 ≤ C) (hd : 0 < δ)
    (hk : 0 ≤ κ) (hl : 0 ≤ L) (hh : δ ≤ h)
    (cost : x ≤ I*δ*(L*κ) + I*δ^2*(L*κ)/h +
            (2*(D*h*κ*L) + 8*(C*δ*(L*κ)))) :
    x ≤ (2*I+2*D+8*C)*h*κ*L := by
  have h1 : I*δ*(L*κ) ≤ I*h*(L*κ) := by gcongr
  have h2 : I*δ^2*(L*κ)/h ≤ I*h*(L*κ) := by
    rw [div_le_iff₀ (hd.trans_le hh)]
    calc
      _ ≤ I*h^2*(L*κ) := by gcongr
      _ = _ := by ring
  have h3 : C*δ*(L*κ) ≤ C*h*(L*κ) := by gcongr
  linarith only [h1,h2,h3,cost]

/-- Uniform constants in the nontrivial and trivial regimes. -/
def rateConst (B c T G g₀ : ℝ) : ℝ := max 1 (max (T*B*G) (B/(min c g₀*g₀)))

theorem upgrade {δ κ L g B c T G g₀ x : ℝ}
    (hd : 0 < δ) (hl : 1 ≤ L) (hb : 1 ≤ B) (hc : 0 < c)
    (ht : 0 ≤ T) (h0 : 0 < g₀) (hg : g₀ ≤ g)
    (hone : x ≤ 1) (hκ : δ*L ≤ g → κ ≤ G*g)
    (small : B*δ*L ≤ c → x ≤ T*(B*δ)*κ*L) :
    x ≤ rateConst B c T G g₀ * min 1 (δ*g*L) := by
  have hl' : 0 < L := by linarith
  have hg' := h0.trans_le hg
  have hb' : 0 < B := by linarith
  have hs : 0 < min c g₀ := lt_min hc h0
  have hraw : x ≤ max (T*B*G) (B/(min c g₀*g₀)) * (δ*g*L) := by
    by_cases h : B*δ*L ≤ min c g₀
    · have hdl : δ*L ≤ g := by
        have h' : δ*L ≤ B*(δ*L) := le_mul_of_one_le_left (by positivity) hb
        linarith only [h', h.trans (min_le_right _ _), hg]
      apply (small (h.trans (min_le_left _ _))).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc
        _ ≤ T*(B*δ)*(G*g)*L := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hκ hdl) (by positivity)) hl'.le
        _ = _ := by ring
    · apply hone.trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hs h0), one_mul]
      have hlt := le_of_not_ge h
      exact (mul_le_mul hlt hg h0.le (by positivity)).trans (le_of_eq (by ring))
  unfold rateConst
  rcases le_total (δ*g*L) 1 with h|h
  · rw [min_eq_right h]
    exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [min_eq_left h, mul_one]
    exact hone.trans (le_max_left _ _)
end SharpV9
