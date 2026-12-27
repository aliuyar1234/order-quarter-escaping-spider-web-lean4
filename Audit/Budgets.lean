module

public import Audit.Pair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! From the lower reserve for log R and the angle budget to all the
single-pair estimates used in the infinite product. -/

@[expose] public section

open Real

namespace Baker

theorem exp_margin {a b C : ℝ} (hc : 0 < C) (h : a + C ≤ b) : C * exp a ≤ exp b := by
  rw [← log_le_iff_le_exp (by positivity), log_mul hc.ne' (exp_pos _).ne', log_exp]
  linarith [log_le_sub_one_of_pos hc]

theorem half_exp {a b : ℝ} (h : a + 1 ≤ b) : exp (-b) ≤ exp (-a) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← log_le_iff_le_exp (by positivity),
    log_mul (exp_pos _).ne' (by norm_num), log_exp]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

namespace Trial.Placed

variable {x : Input} {C : Trial} {N : ℕ} (h : C.Placed x) (hd : Large x.d)

include h hd

theorem reserve : 1000 * (x.d : ℝ)^4 ≤ log C.R := by
  have hpos := zero_lt_one.trans_le hd.one
  apply le_trans _ h.scale
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [hd.logLo, hd.logSpread (by norm_num : (2000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90), log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]

theorem huge : 4 * (x.d : ℝ)^20 ≤ C.R ^ (1/4 : ℝ) := by
  have hp := zero_lt_one.trans_le hd.one
  rw [le_rpow_iff_log_le (by positivity) (zero_lt_one.trans h.one),
    log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [h.reserve hd, log_le_sub_one_of_pos hp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), hd.big,
    le_self_pow₀ hd.one (by norm_num : (4:ℕ) ≠ 0)]

theorem spike : C.R ^ (1/4 : ℝ) ≤ 2 * (C.p : ℝ) := by
  linarith [C.p_bounds.1, h.huge hd, one_le_pow₀ (n := 20) hd.one]

theorem growth : (x.d : ℝ)^20 ≤ (C.D x : ℝ) := by
  have hp : C.p ≤ C.D x := by unfold D; omega
  linarith [h.huge hd, h.spike hd, Nat.cast_le (α := ℝ) |>.mpr hp, Nat.cast_nonneg (α := ℝ) C.p]

theorem sq_le : (x.d : ℝ)^2 ≤ (C.D x : ℝ) ^ (0.1 : ℝ) := by
  apply le_trans _ (rpow_le_rpow (by positivity) (h.growth hd) (by norm_num : (0:ℝ) ≤ 0.1))
  rw [← rpow_natCast_mul (by positivity), show ((20 : ℕ) : ℝ) * 0.1 = (↑(2 : ℕ) : ℝ) by norm_num,
    rpow_natCast]

theorem smallRot : ‖C.rot - 1‖ ≤ x.σ / 4 := by
  have hp := zero_lt_one.trans_le hd.one
  have hk := (Input.Legal.k_range x hd).1
  have ha : 40 * exp ((x.d : ℝ) ^ (0.88 : ℝ)) ≤ (x.d : ℝ) ^ x.k := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (exp_pos _).ne',
      log_exp, log_pow]
    linarith [hd.logLo, hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000)
      (by norm_num : (0.02:ℝ) ≤ 0.90), hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
      (by norm_num : (0.88:ℝ) + 0.01 ≤ 0.90), log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]
  have he : ‖(C.t : ℂ) * Complex.I‖ ≤ x.σ / 8 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    apply h.turn.trans
    rw [Input.σ, exp_neg, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs : x.σ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (Complex.norm_exp_sub_one_le (he.trans (by linarith))).trans (by linarith)

theorem smallPair_inner (z : ℂ) (hz : ‖z‖ ≤ C.R ^ (0.74 : ℝ)) :
    ‖C.left.val z * C.right.val z - 1‖ ≤ x.δ / 4 := by
  have hr := zero_lt_one.trans h.one
  have hδ : x.δ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hδ' : 0 ≤ x.δ := (exp_pos _).le
  have hi : C.R ^ (1/4 : ℝ) * (C.R ^ (0.74 : ℝ) / C.R) ≤ x.δ / 16 := by
    rw [← mul_div_assoc, ← rpow_add hr, rpow_def_of_pos hr, div_le_iff₀ hr, Input.δ,
      ← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_mul (by positivity) hr.ne',
      log_div (exp_pos _).ne' (by norm_num), log_exp]
    linarith [h.reserve hd, hd.big, le_self_pow₀ hd.one (by norm_num : (4:ℕ) ≠ 0),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have hm : (C.m : ℝ) ≤ C.R ^ (1/4 : ℝ) := by
    linarith [C.p_bounds.2, C.m_bounds.2, Nat.cast_nonneg (α := ℝ) C.p]
  have hw : C.p * (‖z‖ / C.R) + C.m * (‖z‖ / ‖C.X‖) ≤ x.δ / 8 := by
    rw [show x.δ / 8 = x.δ / 16 + x.δ / 16 by ring]
    apply add_le_add (_root_.le_trans _ hi) (_root_.le_trans _ hi)
    · gcongr; exact C.p_bounds.2
    · gcongr; exact h.distant
  apply (C.pair_bound z).trans
  have hδ0 : 0 ≤ x.δ / 8 := by positivity
  have he := (abs_le.mp (abs_exp_sub_one_le (show |x.δ / 8| ≤ 1 by
    rw [abs_of_nonneg hδ0]; linarith))).2
  rw [abs_of_nonneg hδ0] at he
  linarith [exp_le_exp.mpr hw]

variable (hx : x.Legal N)

include hx

theorem oldB : x.B ≤ C.R ^ (1/4 : ℝ) := by
  have hd0 := zero_lt_one.trans_le hd.one
  have hy : 0 < ‖x.y‖ := by linarith [hx.degree, hx.scale]
  rw [Input.B, le_rpow_iff_log_le (by positivity) (zero_lt_one.trans h.one), log_rpow hy]
  have ha : 4 * (exp (2 * (x.d : ℝ) ^ (1/4 : ℝ)) * (x.d : ℝ)^2) ≤ log C.R := by
    apply le_trans _ h.scale
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity),
      log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow]
    push_cast
    linarith [hd.logLo, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 0.90),
      hd.spread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (1:ℝ)/4 + 0.01 ≤ 0.90)]
  linarith [mul_le_mul_of_nonneg_left hx.upper (exp_pos (2 * (x.d : ℝ) ^ (1/4 : ℝ))).le]

theorem sizes : C.left.size x.s ∧ C.right.size x.s := by
  have hs := hx.time.trans (rpow_le_self_of_one_le hd.one (by norm_num))
  have ht : (2:ℝ)^x.s ≤ C.R := by
    rw [← log_le_log_iff (by positivity) (zero_lt_one.trans h.one), log_pow]
    have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [h.reserve hd, mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) x.s) hl,
      le_self_pow₀ hd.one (by norm_num : (4:ℕ) ≠ 0), hd.one]
  refine ⟨⟨ht, C.p_bounds.2⟩, ht.trans h.distant, ?_⟩
  have hmp : (C.m : ℝ) ≤ C.p := by linarith [C.m_bounds.2, Nat.cast_nonneg (α := ℝ) C.p]
  exact (hmp.trans C.p_bounds.2).trans (rpow_le_rpow (norm_nonneg _) h.distant (by norm_num))

theorem next (q : ℕ) (E : ℝ) :
    (C.out x q E).σ ≤ x.σ / 2 ∧ (C.out x q E).δ ≤ x.δ / 2 := by
  have hg := h.growth hd
  have hD : 1 ≤ (C.D x : ℝ) := hd.one.trans (Nat.cast_le.mpr (C.increases x))
  constructor
  · apply half_exp
    change (x.d : ℝ) ^ (0.88 : ℝ) + 1 ≤ (C.D x : ℝ) ^ (0.88 : ℝ)
    apply le_trans _ ((h.sq_le hd).trans (rpow_le_rpow_of_exponent_le hD (by norm_num)))
    nlinarith [hx.degree, rpow_le_self_of_one_le hd.one (by norm_num : (0.88:ℝ) ≤ 1)]
  · apply half_exp
    change (x.d : ℝ)^4 + 1 ≤ (C.D x : ℝ)^4
    apply le_trans _ (hg.trans (le_self_pow₀ hD (by norm_num : (4:ℕ) ≠ 0)))
    have h5 := pow_le_pow_right₀ hd.one (by norm_num : (5:ℕ) ≤ 20)
    rw [pow_succ] at h5
    nlinarith [hx.degree, one_le_pow₀ hd.one (n := 4)]

theorem log_grows (ho : C.Output x) : log ‖x.y‖ ≤ log ‖C.Y x‖ :=
  hx.upper.trans ((pow_le_pow_right₀ hd.one (by norm_num : (2:ℕ) ≤ 20)).trans
    ((h.growth hd).trans ho.lower))

theorem grow (ho : C.Output x) (q : ℕ) (E : ℝ) : x.B ≤ (C.out x q E).B := by
  have hy : 1 ≤ ‖x.y‖ := by linarith [hx.scale, hx.degree]
  have hY : 0 < ‖C.Y x‖ := by
    by_contra! hh
    have hl := h.log_grows hd hx ho
    rw [le_antisymm hh (norm_nonneg _), log_zero] at hl
    linarith [hx.degree, hx.lower]
  have hn := (log_le_log_iff (zero_lt_one.trans_le hy) hY).mp (h.log_grows hd hx ho)
  change x.B ≤ ‖C.Y x‖ ^ exp (2 * (C.D x : ℝ) ^ (1/4 : ℝ))
  unfold Input.B
  exact (rpow_le_rpow (norm_nonneg _) hn (exp_pos _).le).trans
    (rpow_le_rpow_of_exponent_le (hy.trans hn) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (C.increases x))
        (by norm_num)) (by norm_num))))

end Trial.Placed
end Baker

#print axioms Baker.Trial.Placed.oldB
#print axioms Baker.Trial.Placed.smallPair_inner
