module

public import Audit.Return

/-! Scales at the second root X. Use the number of old derivative roots
(including the p copies of h) when normalizing the primitive at X. -/

@[expose] public noncomputable section

open Real

namespace Baker.Trial

variable (C : Trial) (x : Input)

def count := x.d - 1 + C.p
def prior : Fin (C.count x) → ℂ := Fin.append x.roots (fun _ : Fin C.p => C.h)
def shifts (i : Fin (C.count x)) := C.prior x i / C.X
def K := C.rot * (x.d : ℂ) * x.a * (-1 / C.h)^C.p * C.X^(C.count x + 1)
def rescale (g : ℂ → ℂ) (z : ℂ) := g (C.X * z) / C.K x

theorem D_eq : C.D x = C.count x + C.m + 1 := rfl

namespace Placed

variable {C x} {N : ℕ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)

include h hd

theorem r_big : 1000 * (x.d : ℝ)^2 ≤ log C.R :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd.one (by norm_num : (2:ℕ) ≤ 4))
    (by norm_num)) (h.reserve hd)

theorem r_large : 1000000 ≤ log C.R := by
  linarith [h.r_big hd, le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0), hd.big]

omit hd in
theorem logX : 70 * log C.R ≤ log ‖C.X‖ := by
  have hh := log_le_log (pow_pos (zero_lt_one.trans h.one) 70) h.remote
  simpa only [log_pow, Nat.cast_ofNat] using hh

theorem d_p : 1000000 * (x.d : ℝ) ≤ (C.p : ℝ) := by
  have hm := pow_le_pow_right₀ hd.one (by norm_num : (2:ℕ) ≤ 20)
  nlinarith [hd.big, h.huge hd, h.spike hd]

theorem p_big : 1000000000000 ≤ (C.p : ℝ) := by linarith [h.d_p hd, hd.big]

theorem m_p : (C.p : ℝ) ≤ 2000000 * C.m := by linarith [C.m_bounds.1, h.p_big hd]

theorem count_bounds : (C.p : ℝ) ≤ C.count x ∧ (C.count x : ℝ) ≤ 1.000001 * C.p := by
  rw [count, Nat.cast_add, Nat.cast_sub (by exact_mod_cast hd.one : 1 ≤ x.d), Nat.cast_one]
  constructor <;> linarith [h.d_p hd, hd.one]

theorem degree_bounds : (C.p : ℝ) ≤ C.D x ∧ (C.D x : ℝ) ≤ 1.000002 * C.p := by
  rw [C.degree x (by exact_mod_cast zero_lt_one.trans_le hd.one), Nat.cast_add, Nat.cast_add]
  constructor <;> linarith [C.m_bounds.2, h.d_p hd, hd.one, Nat.cast_nonneg (α := ℝ) C.m]

omit hd in
theorem p_le : (C.p : ℝ) ≤ C.R :=
  C.p_bounds.2.trans (rpow_le_self_of_one_le h.one.le (by norm_num))

theorem log_r_small : log (log C.R) ≤ 0.01 * log C.R := by
  have hr := log_pos h.one
  have ht := log_le_sub_one_of_pos (show 0 < log C.R / 1000 by positivity)
  rw [log_div hr.ne' (by norm_num)] at ht
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000), h.r_large hd]

theorem x_room : 20000 * x.d * log C.R ≤ (C.p : ℝ) := by
  have hr := log_pos h.one
  have hp := zero_lt_one.trans_le hd.one
  suffices 2 * (20000 * x.d * log C.R) ≤ C.R ^ (1/4 : ℝ) by linarith [h.spike hd]
  rw [le_rpow_iff_log_le (by positivity) (zero_lt_one.trans h.one),
    log_mul (by norm_num) (by positivity), log_mul (by positivity) hr.ne',
    log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20000), h.r_large hd,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), h.log_r_small hd,
    log_le_sub_one_of_pos hp, h.r_big hd, le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0)]

theorem far : 1000000 * C.R^2 ≤ ‖C.X‖ := by
  apply le_trans _ h.remote
  apply le_trans _ (pow_le_pow_right₀ h.one.le (by norm_num : (3:ℕ) ≤ 70))
  rw [pow_succ' C.R 2]
  have hl : 1000000 ≤ C.R := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans h.one), h.r_large hd]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

theorem tiny : C.R / ‖C.X‖ ≤ 0.001 ∧ (C.count x : ℝ) * (C.R / ‖C.X‖) ≤ 0.001 := by
  have hr := zero_lt_one.trans h.one
  have hn := norm_pos_iff.mpr h.nz.2
  rw [div_le_iff₀ hn, ← mul_div_assoc, div_le_iff₀ hn]
  have hp := h.p_le
  have hc := (h.count_bounds hd).2
  constructor <;> nlinarith [h.far hd, h.one]

include hx

theorem prior_le (i : Fin (C.count x)) : ‖C.prior x i‖ ≤ C.R := by
  have hr := zero_lt_one.trans h.one
  unfold prior
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (hx.old j).trans ((le_log_iff_exp_le hr).mp (by linarith [hx.upper, h.r_big hd, h.r_large hd]))
  rw [Fin.append_right]; exact le_rfl

theorem shifts_le (i : Fin (C.count x)) : ‖C.shifts x i‖ ≤ C.R / ‖C.X‖ := by
  rw [shifts, norm_div]; exact div_le_div_of_nonneg_right (h.prior_le hd hx i) (norm_nonneg _)

theorem K_ne : C.K x ≠ 0 := by
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  have hd' : (x.d : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hd.one).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hd') hx.nz)
    (pow_ne_zero _ (div_ne_zero (by norm_num) h.nz.1))) (pow_ne_zero _ h.nz.2)

theorem logK : log ‖C.K x‖ = log x.d + log ‖x.a‖ - C.p * log C.R +
    (x.d + (C.p : ℝ)) * log ‖C.X‖ := by
  have hr := zero_lt_one.trans h.one
  have hx' := norm_pos_iff.mpr h.nz.2
  have hd' := zero_lt_one.trans_le hd.one
  have ha := norm_pos_iff.mpr hx.nz
  have hc : C.count x + 1 = x.d + C.p := by unfold count; have := hx.big; omega
  simp only [K, hc, norm_mul, norm_pow, norm_div, norm_neg, norm_one, C.unit,
    Complex.norm_natCast, one_mul, ← show C.R = ‖C.h‖ from rfl]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul hd'.ne' ha.ne', log_pow, log_pow, log_div one_ne_zero hr.ne', log_one, Nat.cast_add]
  ring

theorem logLead : log ‖C.lead x‖ = log x.d + log ‖x.a‖ - C.p * log C.R -
    C.m * log ‖C.X‖ - log (C.D x) := by
  have hr := zero_lt_one.trans h.one
  have hx' := norm_pos_iff.mpr h.nz.2
  have hd' := zero_lt_one.trans_le hd.one
  have hD : 0 < (C.D x : ℝ) := hd'.trans_le (Nat.cast_le.mpr (C.increases x))
  have ha := norm_pos_iff.mpr hx.nz
  simp only [lead, norm_div, norm_mul, norm_pow, norm_neg, norm_one, Complex.norm_natCast,
    C.unit, one_mul, ← show C.R = ‖C.h‖ from rfl]
  rw [log_div (by positivity) hD.ne', log_mul (by positivity) (by positivity),
    log_mul hd'.ne' ha.ne', log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_div one_ne_zero hr.ne', log_div one_ne_zero hx'.ne', log_one]
  ring

end Placed
end Baker.Trial

#print axioms Baker.Trial.Placed.logK
