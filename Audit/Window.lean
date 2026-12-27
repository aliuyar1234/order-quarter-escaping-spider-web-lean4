module

public import Audit.Terminal

/-! The window for the penultimate iterate. In case II the leading
endpoint factor d exp(W) / W is used in place of d exp(W) / (d+W).
Both centers are used only to locate the exact fixed point. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

theorem Large.tube_cost {d : ℕ} (hd : Large d) : (d:ℝ) * tube d ≤ narrow/1000 := by
  have hp := zero_lt_one.trans_le hd.one
  apply le_trans _ (below_narrow (s := (d:ℝ) ^ (0.02:ℝ)) (by linarith [hd.enormous]))
  rw [tube, ← log_le_iff_le_exp (by positivity), log_mul hp.ne' (exp_pos _).ne', log_exp]
  linarith [hd.logHi, hd.enormous, hd.spread (by norm_num : (10:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) + 0.01 ≤ 0.94),
    rpow_le_rpow_of_exponent_le hd.one (by norm_num : (0.01:ℝ) ≤ 0.02)]

namespace Input

def active (x : Input) : Prop := 1.22 < x.E ∨ 0 < x.q

def boost (x : Input) (r : ℝ) := if 1.22 < x.E then 1 else (x.d : ℝ) / x.W r * exp (x.W r)

def twist (x : Input) (r β : ℝ) := if 1.22 < x.E then 0 else x.W r * (x.ψ r β - β)

def aim (x : Input) (r : ℝ) (v : ℂ) (β : ℝ) :=
  x.model (x.turn v (x.ψ r β)) (x.n+1) * cis (x.twist r β) * x.boost r

variable {x : Input} {r : ℝ} {N : ℕ} (hs : x.Scale r) (hx : x.Legal N) (hd : Large x.d)

theorem continuous_model (x : Input) (i : ℕ) : Continuous (fun t => x.model t i) := by
  induction i with
  | zero => simp only [model, cis]; fun_prop
  | succ i ih => simp only [model, cis]; fun_prop

theorem continuous_aim (x : Input) (r : ℝ) (v : ℂ) : Continuous (x.aim r v) := by
  have hc : Continuous (fun β => x.twist r β) := by
    unfold twist ψ
    split_ifs <;> fun_prop
  unfold aim
  exact (((x.continuous_model (x.n+1)).comp (x.continuous_turn r v)).mul
    (show Continuous (fun β => cis (x.twist r β)) by unfold cis; fun_prop)).mul_const _

include hs hx hd

theorem Scale.room : 1000 * (x.d:ℝ)^2 ≤ r := by
  have hp := zero_lt_one.trans_le hd.one
  apply le_trans _ (hs.lower hx hd)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [hd.logLo, hd.logSpread (by norm_num : (2000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90), log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]

theorem Scale.room_d : 1000 * (x.d:ℝ) ≤ r :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0)) (by norm_num)).trans
    (hs.room hx hd)

theorem Scale.first_window (he : 1.22 < x.E) : x.u x.n ≤ 0.739*r ∧
    89*r ≤ x.u (x.n+1) ∧ 0.8995*x.d*r ≤ x.E*x.u (x.n+1) ∧ x.u (x.n+1) ≤ 0.74*x.d*r := by
  have hu := hx.u_bounds hd x.n
  have hb := hx.L_pos.trans_le (hx.base_ge x.n)
  have hf := hs.first he
  rw [target_base] at hf
  have hlo := mul_le_mul_of_nonneg_right he.le hb.le
  have hi := mul_le_mul_of_nonneg_right hx.mantissa.2 hb.le
  have h1 : x.u x.n ≤ 0.739*r := by linarith [hu.2]
  have h2 : 0.8998*r ≤ x.E*x.u x.n := by
    linarith [mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ x.E by linarith)]
  have hr : 0 < r := (exp_pos _).trans_le (hs.lower hx hd)
  have h3 : |log ‖x.a‖| ≤ r/1000 := by linarith [hx.lead, hx.upper, hs.room hx hd]
  have h4 := mul_le_mul hx.mantissa.2 h3 (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (neg_le_abs (log ‖x.a‖)) (by linarith : 0 ≤ x.E)
  rw [hx.u_succ]
  exact ⟨h1, by linarith [mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg (α := ℝ) x.d),
      (abs_le.mp h3).1],
    by linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) x.d),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) x.d) hr.le],
    by linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) x.d),
      mul_le_mul_of_nonneg_right hd.one hr.le, (abs_le.mp h3).2]⟩

theorem Scale.W_range (he : x.E ≤ 1.22) (hq : 0 < x.q) :
    5000 * x.d * r ≤ x.W r ∧ x.W r ≤ 10000 * x.d * r := by
  have hr := (exp_pos _).trans_le (hs.lower hx hd)
  have hp := zero_lt_one.trans_le hd.one
  have hm := (hs.middle he hq).1
  have h1 := evenFloor_bounds (rpow_nonneg (exp_pos r).le (1/4:ℝ))
  have h2 : (exp r) ^ (1/4:ℝ) * exp (x.u x.n) / exp r = 10000*x.d*r := by
    rw [← hm, rpow_def_of_pos (exp_pos _), log_exp, ← exp_add, ← exp_sub,
      show r * (1/4:ℝ) + (0.75*r + log (10000*x.d*r)) - r = log (10000*x.d*r) by ring,
      exp_log (by positivity)]
  have h3 : 4 ≤ (exp r) ^ (1/4:ℝ) := by
    rw [rpow_def_of_pos (exp_pos _), log_exp]
    linarith [add_one_le_exp (r*(1/4)), hs.room_d hx hd, hd.big]
  unfold W
  constructor
  · have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (exp r) ^ (1/4:ℝ) ≤ 2*(evenFloor ((exp r)^(1/4:ℝ)) : ℝ) by linarith [h1.1])
      (exp_pos (x.u x.n)).le) (exp_pos r).le
    rw [h2, mul_assoc (2:ℝ), mul_div_assoc] at h4
    linarith
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1.2 (exp_pos _).le)
      (exp_pos _).le).trans_eq h2

theorem Scale.W_cost (he : x.E ≤ 1.22) (hq : 0 < x.q) :
    1 ≤ x.W r ∧ (x.d:ℝ)/x.W r ≤ narrow/10000 ∧ x.W r * tube x.d ≤ narrow/1000 := by
  have hr := (exp_pos _).trans_le (hs.lower hx hd)
  have hp := zero_lt_one.trans_le hd.one
  have hw := hs.W_range hx hd he hq
  have hd' := mul_le_mul_of_nonneg_right hd.one hr.le
  have hw' : 1 ≤ x.W r := by linarith [hw.1, hs.room_d hx hd, hd.big]
  refine ⟨hw', ?_, ?_⟩
  · have hl : 1/r ≤ narrow/1000 := by
      rw [one_div, ← exp_log hr, ← exp_neg]
      apply below_narrow
      linarith [(le_log_iff_exp_le hr).mpr (hs.lower hx hd), hd.enormous,
        rpow_le_rpow_of_exponent_le hd.one (by norm_num : (0.02:ℝ) ≤ 0.90)]
    have h : (x.d:ℝ)/x.W r ≤ 1/r/5000 := by
      rw [div_le_div_iff₀ (zero_lt_one.trans_le hw') (by norm_num : (0:ℝ) < 5000),
        div_mul_eq_mul_div, le_div_iff₀ hr]; linarith [hw.1]
    linarith [narrow_pos]
  have hbase := (hx.u_bounds hd x.n).2
  have hr' : r ≤ 2 * (exp (2 * (x.d:ℝ) ^ (0.90:ℝ)) * (x.d:ℝ)^2) := by
    have hh := mul_le_mul (hx.reserve_n hd) hx.upper (by linarith [hx.lower, hd.one]) (exp_pos _).le
    linarith [(hs.middle he hq).2.1, show x.base x.n ≤ _ from hh]
  apply le_trans (mul_le_mul_of_nonneg_right (hw.2.trans (mul_le_mul_of_nonneg_left hr'
    (by positivity))) (show 0 ≤ tube x.d from (exp_pos _).le))
  apply le_trans _ (below_narrow (s := (x.d:ℝ) ^ (0.02:ℝ)) (by linarith [hd.enormous]))
  rw [tube, ← log_le_iff_le_exp (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (by positivity), log_mul (by norm_num) hp.ne',
    log_mul (by norm_num) (by positivity), log_mul (exp_pos _).ne' (by positivity), log_pow,
    log_exp, log_exp]
  push_cast
  linarith [hd.enormous, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000), hd.logSpread
      (by norm_num : (1000:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 0.90),
    hd.spread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.90:ℝ)+0.01 ≤ 0.94),
    rpow_le_rpow_of_exponent_le hd.one (by norm_num : (0.02:ℝ) ≤ 0.90)]

end Input
end Baker
