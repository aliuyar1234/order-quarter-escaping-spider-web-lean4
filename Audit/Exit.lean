module

public import Audit.Peak

/-! Bounds on the output. In particular the lower bound for log |Y| is
sharp enough to retain the length margin for both nonterminal rows. -/

@[expose] public section

open Real

namespace Baker.Trial

variable {C : Trial} {x : Input} {N : ℕ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)

theorem Output.Y_large (ho : C.Output x) : 1 < ‖C.Y x‖ :=
  (log_pos_iff (norm_nonneg _)).mp (lt_of_lt_of_le (by unfold D; positivity) ho.lower)

theorem Output.B_large (ho : C.Output x) : ‖C.Y x‖ ≤ (C.out x 0 0).B :=
  self_le_rpow_of_one_le ho.Y_large.le (one_le_exp_iff.mpr (by positivity))

include h hd

theorem Placed.X_Y (ho : C.Output x) : 2 * ‖C.X‖ ≤ ‖C.Y x‖ := by
  have hp := norm_pos_iff.mpr h.nz.2
  rw [← log_le_log_iff (by positivity) (zero_lt_one.trans ho.Y_large), log_mul (by norm_num) hp.ne']
  linarith [(log_le_iff_le_exp hp).mpr ho.outer, h.logX, h.r_large hd,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

include hx

theorem Placed.y_X : 2 * ‖x.y‖ ≤ ‖C.X‖ := by
  have hp : 0 < ‖x.y‖ := by linarith [hx.scale, hx.degree]
  rw [← log_le_log_iff (by positivity) (norm_pos_iff.mpr h.nz.2), log_mul (by norm_num) hp.ne']
  linarith [h.logX, h.r_large hd, h.r_big hd, hx.upper,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Placed.logY : C.p * (log ‖C.X‖ - 1.01 * log C.R) ≤ log ‖C.Y x‖ ∧
    log ‖C.Y x‖ ≤ C.D x * log ‖C.X‖ := by
  obtain ⟨hlo, hhi⟩ := h.peak_size hd hx
  have hp := (exp_pos _).trans_le hlo
  have hk := norm_pos_iff.mpr (h.K_ne hd hx)
  have hy : C.Y x ≠ 0 := fun he => (norm_pos_iff.mp hp) (by simp [he])
  rw [← le_log_iff_exp_le hp, norm_div, log_div (norm_pos_iff.mpr hy).ne' hk.ne', h.logK hd hx] at hlo
  rw [← log_le_iff_le_exp hp, norm_div, log_div (norm_pos_iff.mpr hy).ne' hk.ne', h.logK hd hx] at hhi
  have hR := h.r_large hd
  have hX : 0 ≤ log ‖C.X‖ := by linarith [h.logX]
  have h1 : log C.R ≤ C.p := by
    linarith [h.x_room hd, mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le]
  have h2 := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) C.p)
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.d) hX
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) C.m) hX
  rw [C.degree x (by have := hx.big; omega), Nat.cast_add, Nat.cast_add]
  constructor <;> linarith [h.r_big hd, hx.upper, (abs_le.mp hx.lead).1,
    (abs_le.mp hx.lead).2, hd.logLo, log_le_sub_one_of_pos (zero_lt_one.trans_le hd.one), h.d_p hd]

theorem Placed.output (hX : log ‖C.X‖ ≤ 20000 * x.d * log C.R) : C.Output x := by
  obtain ⟨hl, hu⟩ := h.logY hd hx
  have hb := h.degree_bounds hd
  have hR := h.r_large hd
  have hp := h.p_big hd
  have hD : 1 ≤ (C.D x : ℝ) := by linarith [hb.1]
  have hXL : log ‖C.X‖ ≤ C.D x := (hX.trans (h.x_room hd)).trans hb.1
  have hh := mul_le_mul_of_nonneg_left h.logX (Nat.cast_nonneg (α := ℝ) C.p)
  have hr := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) C.p)
  have hm := mul_le_mul_of_nonneg_right C.m_bounds.2 (by linarith [h.logX] : 0 ≤ log ‖C.X‖)
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) C.m) (by linarith [h.logX] : 0 ≤ log ‖C.X‖)
  have h1 : log C.R ≤ C.p := by
    linarith [h.x_room hd, mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le]
  have h2 : 10 * C.D x ≤ log ‖C.Y x‖ := by linarith [hb.2]
  refine ⟨by linarith, hu.trans ?_, ?_, ?_⟩
  · rw [sq]; exact mul_le_mul_of_nonneg_left hXL (by positivity)
  · rw [h.logLead hd hx, abs_le]
    constructor <;> linarith [h.r_big hd, hx.upper, (abs_le.mp hx.lead).1, (abs_le.mp hx.lead).2,
      log_nonneg hD, log_le_sub_one_of_pos (zero_lt_one.trans_le hD), hd.logLo, hb.2,
      log_le_sub_one_of_pos (zero_lt_one.trans_le hd.one), h.d_p hd]
  exact (log_le_iff_le_exp (norm_pos_iff.mpr h.nz.2)).mp (by linarith)

end Baker.Trial

#print axioms Baker.Trial.Placed.output
