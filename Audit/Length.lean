module

public import Audit.Edge

/-! The extra gain in row II pays for the missing iterate in the
next request. The lower bound is uniform in the angular parameter. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

def Input.rate (x : Input) := if 1.22 < x.E then 0.88*x.E else 0.001

namespace Trial

def goal (C : Trial) (x : Input) := (C.D x:ℝ)^x.q*x.rate
def endlog (C : Trial) (x : Input) := C.goal x * log ‖C.Y x‖

theorem goal_drop (C : Trial) {x : Input} (he : ¬1.22 < x.E) (hq : 0 < x.q) :
    C.goal x = target (C.D x) (x.q-1) (0.001*C.D x) := by
  rw [goal, Input.rate, ite_eq_right he, target, ← pow_sub_one_mul (by omega : x.q ≠ 0)]
  ring

theorem demand.path {C : Trial} {x : Input} {b : ℂ} {H : Set ℂ} (hk : x.active)
    (h : C.demand x b H) : ∃ q E, C.goal x = target (C.D x) q E ∧ request (C.exit x b) (C.D x) q E H := by
  unfold demand at h
  split at h
  next he => exact ⟨_, _, by rw [goal, Input.rate, ite_eq_left he]; rfl, h⟩
  next he =>
    have hq := hk.resolve_left he
    rw [ite_eq_left hq] at h; exact ⟨_, _, C.goal_drop he hq, h⟩

variable {C : Trial} {x : Input} {N : ℕ} (h : C.Placed x) (hd : Large x.d)
  (hx : x.Legal N) (ho : C.Output x) (hk : x.active)

include h hd hx ho hk

theorem Placed.endlog_span (hD : Large (C.D x)) :
    1.07 * log ‖C.Y x‖ ≤ C.endlog x ∧ C.endlog x ≤ log (C.roof x) := by
  have ht := (hx.time_bound hd).trans (h.sq_le hd)
  obtain ⟨q, E, hl⟩ := next_label hx hD (C.increases x) ht
  have he : C.goal x = target (C.D x) q E ∧ 1.07 ≤ C.goal x := by
    by_cases hh : 1.22 < x.E
    · obtain ⟨rfl, rfl⟩ := hl.shrink hh
      rw [goal, Input.rate, ite_eq_left hh]
      exact ⟨rfl, le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hD.one))⟩
    have hq := hk.resolve_left hh
    obtain ⟨hj, rfl⟩ := hl.drop (not_lt.mp hh) hq
    rw [C.goal_drop hh hq, show x.q-1 = q by omega, target]
    exact ⟨rfl, le_trans (by linarith [hD.big]) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD.one))⟩
  have hy := log_pos ho.Y_large
  refine ⟨mul_le_mul_of_nonneg_right he.2 hy.le, ?_⟩
  change C.goal x * _ ≤ log (‖C.Y x‖ ^ exp (2 * (C.D x:ℝ) ^ (1/4:ℝ)))
  rw [log_rpow (zero_lt_one.trans ho.Y_large), he.1]
  exact mul_le_mul_of_nonneg_right (hl.hi.trans (exp_le_exp.mpr (by
    linarith [show 0 ≤ (C.D x:ℝ)^(1/4:ℝ) by positivity]))) hy.le

end Trial

namespace Family

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I)

include hx hd

theorem logX_aim : |log ‖(F.trial s).X‖ - log ‖x.aim F.r F.v (x.β s)‖| ≤ 1 :=
  (log_relative (F.scale.aim_ne hx hd F.active _ _) (F.within s) (by norm_num)).2.trans (by norm_num)

theorem X_high (he : 1.22 < x.E) : log ‖(F.trial s).X‖ ≤ 0.741*x.d*F.r := by
  have hh := F.logX_aim hx hd s
  rw [F.scale.log_aim hx hd F.active, Input.boost, ite_eq_left he, log_one] at hh
  have hr := (exp_pos _).trans_le (F.scale.lower hx hd)
  linarith [(abs_le.mp hh).2, (F.scale.first_window hx hd he).2.2.2,
    mul_le_mul_of_nonneg_right hd.one hr.le, F.scale.room_d hx hd, hd.big]

theorem gain : 0.77*x.d*F.r ≤ x.rate * (log ‖(F.trial s).X‖ - 1.01*F.r) := by
  have hh := F.logX_aim hx hd s
  have hr := (exp_pos _).trans_le (F.scale.lower hx hd)
  have hp := F.scale.room_d hx hd
  have hd' := mul_le_mul_of_nonneg_right hd.one hr.le
  rw [Input.rate]; split
  next he =>
    rw [F.scale.log_aim hx hd F.active, Input.boost, ite_eq_left he, log_one] at hh
    linarith [(F.scale.first_window hx hd he).2.2.1, hx.mantissa.2,
      mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (by linarith : 0 ≤ x.E),
      mul_le_mul_of_nonneg_right hx.mantissa.2 hr.le, hd.big]
  next he =>
    linarith [(F.scale.second_window hx hd F.active (not_lt.mp he) F.v (x.β s)).1, (abs_le.mp hh).1, hd.big]

theorem length : ((F.trial s).D x:ℝ)^(x.q+1)*(0.751*x.d*F.r + 6) < (F.trial s).endlog x := by
  let C := F.trial s
  have h := F.placed hx hd s
  have hr := (exp_pos _).trans_le (F.scale.lower hx hd)
  have hd' := mul_le_mul_of_nonneg_right hd.one hr.le
  have ht : 0 ≤ x.rate := by unfold Input.rate; split <;> linarith
  have hv := mul_le_mul_of_nonneg_left (F.gain hx hd s) (Nat.cast_nonneg (α := ℝ) C.p)
  have hh := (h.logY hd hx).1
  rw [F.logR] at hh
  rw [Trial.endlog, Trial.goal, pow_succ, mul_assoc, mul_assoc _ x.rate]
  apply mul_lt_mul_of_pos_left _ (by unfold Trial.D; positivity)
  have hl : 1.000002*(0.751*x.d*F.r + 6) < 0.77*x.d*F.r := by
    linarith [F.scale.room_d hx hd, hd.big]
  linarith [mul_lt_mul_of_pos_left hl (show 0 < (C.p:ℝ) from by linarith [h.p_big hd]),
    mul_le_mul_of_nonneg_left hh ht, mul_le_mul_of_nonneg_right (h.degree_bounds hd).2
      (by positivity : 0 ≤ 0.751*x.d*F.r + 6)]

end Family
end Baker
