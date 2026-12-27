module

public import Audit.Mouth

/-! Every regular inverse stays strictly below the outer edge. A
crossing in this chart is followed immediately by very large points. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker.Trial

def Admit (C : Trial) (x : Input) (W : ℂ) := 2*x.d*x.L < C.alt W ∧
  C.alt W < log (C.roof x) ∧ |W.im| ≤ 1

variable {C : Trial} {x : Input} {N : ℕ} {b Z W : ℂ} {g : ℂ → ℂ} (h : C.Placed x)
  (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)
  (hc : C.Corridor x (C.roof x))

include h hd

theorem Placed.lab : 1000*log C.R ≤ C.p ∧ 1e11 ≤ (C.D x:ℝ) := by
  constructor
  · linarith [h.x_room hd, mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le, log_pos h.one]
  linarith [h.p_big hd, (h.degree_bounds hd).1]

include ho in
theorem Placed.headroom : 100*log ‖C.X‖ ≤ log (C.roof x) := by
  have hl := (log_le_iff_le_exp (norm_pos_iff.mpr h.nz.2)).mpr ho.outer
  have hu := ho.cap h hd
  change 100*log ‖C.Y x‖ ≤ log (C.roof x)/2 at hu
  linarith [log_pos ho.Y_large]

include hx in
theorem Placed.floor_low : 100*x.d*x.L ≤ log C.R := by
  have hp := (mul_le_mul_of_nonneg_left hx.upper (Nat.cast_nonneg (α := ℝ) x.d))
  unfold Input.L
  linarith [h.reserve hd, show (x.d:ℝ) * (x.d:ℝ)^2 ≤ (x.d:ℝ)^4 by
    rw [mul_comm, ← pow_succ]; exact pow_le_pow_right₀ hd.one (by norm_num), h.r_large hd]

include hx ho hp hc

theorem Corridor.above (hz : Z ∈ C.strip x) (he : C.alt Z = log (C.roof x)) :
    log (C.roof x) < log ‖g (C.west Z)‖ := by
  have ht := h.headroom hd ho
  unfold alt at he
  have hl : 10 ≤ Z.re := by linarith [h.logX, h.r_large hd]
  apply lt_of_lt_of_le _ (hc.remote_growth h hd hx ho hp hz hl)
  linarith [mul_le_mul_of_nonneg_right (h.lab hd).2 (by linarith : 0 ≤ Z.re), h.logX, h.r_large hd]

theorem Corridor.rung (ha : |(C.pole x).im| ≤ 0.31) (hw : C.Admit x W) : ∃ Z, C.Rung x g Z W := by
  refine hc.solve h hd hx hp ho ?_ ?_ ?_
  · rw [(h.pole_shift hd hx _).2]; exact hw.1.le
  · intro Z hz he
    have heq : C.alt Z = log (C.roof x) := (h.west_log Z).symm.trans (congrArg log he)
    rw [(h.pole_shift hd hx _).2]; exact (hw.2.1.trans (hc.above h hd hx ho hp hz heq)).le
  rw [Complex.add_im]; exact (abs_add_le _ _).trans (by linarith [hw.2.2])

theorem Rung.below (hz : C.Rung x g Z W) (hw : C.Admit x W) : C.alt Z < log (C.roof x) := by
  apply lt_of_le_of_ne (strip_iff.mp hz.1).2.1
  intro he
  have hh := hc.above h hd hx ho hp hz.1 he
  rw [hz.apply h hd hx hp hc, h.west_log] at hh; exact hh.not_ge hw.2.1.le

theorem Rung.up (hz : C.Rung x g Z W) (hl : 10 ≤ Z.re) : log ‖C.X‖ ≤ W.re := by
  have hh := hc.remote_growth h hd hx ho hp hz.1 hl
  rw [hz.apply h hd hx hp hc, h.west_log] at hh
  have hu : log ‖C.X‖ ≤ 2*C.D x := by
    by_contra! hbad
    have ht : 1.000002*C.D x < log ‖C.X‖ - 1.01*log C.R := by
      linarith [(h.degree_bounds hd).1, (h.lab hd).1, (h.lab hd).2]
    linarith [mul_lt_mul_of_pos_left ht (show 0 < (C.p:ℝ) by linarith [h.p_big hd]),
      mul_le_mul_of_nonneg_right (h.degree_bounds hd).2 (Nat.cast_nonneg (α := ℝ) (C.D x)),
      (h.logY hd hx).1, ho.upper]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (C.D x)), h.logX, h.r_large hd]

end Baker.Trial
