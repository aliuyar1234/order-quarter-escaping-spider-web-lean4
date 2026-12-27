module

public import Audit.Endpoint

/-! The W-fold phase amplification. An estimate only modulo a fixed
angular error at time n is insufficient here. -/

@[expose] public section

open Real Set

namespace Baker.Input

variable {x : Input} {r β t : ℝ} {N : ℕ} {z v X : ℂ} (hs : x.Scale r) (hx : x.Legal N)
  (hd : Large x.d) (he : x.E ≤ 1.22) (hq : 0 < x.q) (hv : ‖v‖ = 1)
  (ha : x.a * v ^ x.d = v * ‖x.a‖) (hβ : |β| ≤ 0.3/x.d)

include hx hd in
theorem tube_log {s : ℝ} (hz : ‖z / x.model s x.n - 1‖ ≤ tube x.d) :
    z ≠ 0 ∧ |log ‖z‖ - x.u x.n| ≤ 1 := by
  have ht := Legal.tube_small hd
  obtain ⟨hn, hl⟩ := log_relative (model_ne hx s x.n) hz (by linarith)
  rw [model_norm hx, log_exp] at hl
  exact ⟨hn, by linarith⟩

include hx hq hv ha in
theorem scale_ratio (β : ℝ) :
    ((x.trial r v β X).p : ℂ) * (-(x.model (x.trial r v β X).t x.n / (x.trial r v β X).h)) =
      x.W r * cis (x.ψ r β - β) := by
  have hm : x.model (x.trial r v β X).t x.n = v * exp (x.u x.n) * cis (x.ψ r β) := by
    have hh := phase_after hx hv ha (x.ψ r β) hq le_rfl
    rw [Nat.sub_self, angle, S, zero_mul, sub_zero, pow_zero, div_one] at hh
    exact hh
  have hn : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; exact zero_lt_one)
  have hh : (x.trial r v β X).h = -(v * exp r) * cis β := rfl
  have hc : cis β ≠ 0 := Complex.exp_ne_zero _
  have hc' : cis (x.ψ r β-β) = cis (x.ψ r β)/cis β := by
    rw [eq_div_iff hc, ← cis_add, sub_add_cancel]
  rw [hm, Trial.p, x.trial_norm hv, W, hh, hc']
  have hr := Complex.ofReal_ne_zero.mpr (exp_pos r).ne'
  push_cast
  field_simp

include hs hx hd he hq hβ

theorem Scale.angle_cost : x.W r * |x.ψ r β - β| ≤ 1 ∧
    x.W r * (x.ψ r β - β)^2 ≤ narrow/1000 := by
  have hp := zero_lt_one.trans_le hd.one
  have hc := hs.W_cost hx hd he hq
  have hw := zero_lt_one.trans_le hc.1
  have hl : x.W r * |x.ψ r β - β| ≤ 1 := by
    have hm := (le_div_iff₀ hp).mp hβ
    have hh : |x.φ - x.d * β| ≤ 1 := by
      apply (abs_sub _ _).trans
      rw [φ, ite_eq_left hq, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 0.7)]
      linarith
    rw [ψ, ite_eq_right (not_lt.mpr he), ite_eq_left hq, div_sub' (by positivity),
      show x.W r * β + x.φ - (x.d + x.W r) * β = x.φ - x.d*β by ring,
      abs_div, abs_of_pos (by positivity : 0 < x.d+x.W r), ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh hw.le]
  have h1 : |x.ψ r β - β| ≤ x.d / x.W r := (le_div_iff₀ hw).mpr (by linarith [hd.one])
  have h2 := mul_le_mul_of_nonneg_right hl (abs_nonneg (x.ψ r β - β))
  rw [mul_assoc, ← sq, sq_abs] at h2
  exact ⟨hl, by linarith [hc.2.1, narrow_pos]⟩

include hv ha in
theorem Scale.factor_gain (hz : ‖z / x.model (x.trial r v β X).t x.n - 1‖ ≤ tube x.d)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(x.trial r v β X).left.val (z*t) / (exp (x.W r*t) * cis (x.twist r β)) - 1‖ ≤
      narrow/100 + 2*(1-t) := by
  let C := x.trial r v β X
  have hR : C.R = exp r := x.trial_norm hv _ _ _
  have hr := (exp_pos _).trans_le (hs.lower hx hd)
  have hr' : 100001000 ≤ 0.1*r := by linarith [hs.room_d hx hd, hd.trillion]
  have hc := hs.W_cost hx hd he hq
  have hn := tube_log hx hd hz
  have hht : ‖z*t/C.h‖ ≤ exp (-0.24*r) := by
    rw [norm_div, norm_mul, Complex.norm_real, norm_of_nonneg ht.1, ← show C.R = ‖C.h‖ from rfl, hR]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ht.2) (exp_pos _).le)
    rw [← log_le_iff_le_exp (div_pos (norm_pos_iff.mpr hn.1) (exp_pos _)),
      log_div (norm_ne_zero_iff.mpr hn.1) (exp_pos _).ne', log_exp]
    linarith [(abs_le.mp hn.2).2, (hs.middle he hq).2.2]
  have hp : (C.p : ℝ)*‖-(z*t/C.h)‖^2 ≤ narrow/1000 := by
    rw [norm_neg]
    apply le_trans (mul_le_mul C.p_bounds.2 (pow_le_pow_left₀ (norm_nonneg _) hht _)
      (by positivity) (by rw [hR]; positivity))
    apply le_trans _ (below_narrow hr')
    rw [hR, rpow_def_of_pos (exp_pos _), log_exp, ← exp_natCast_mul, ← exp_add, exp_le_exp]
    push_cast; linarith
  obtain ⟨hl, hu⟩ := hs.angle_cost hx hd he hq hβ
  rw [twist, ite_eq_right (not_lt.mpr he)]
  change ‖(1-z*t/C.h)^C.p / _ - 1‖ ≤ _
  rw [sub_eq_add_neg 1]
  have hm : ‖-(z*t/C.h)‖ ≤ 1/2 := by
    rw [norm_neg]; rw [neg_mul] at hht
    linarith [small_exp (show 100 ≤ 0.24*r by linarith)]
  apply power_gain ht hc.1 hl hu hm hp
  have heq : (C.p:ℂ)*(-(z*t/C.h)) - ↑(x.W r*t)*cis (x.ψ r β-β) =
      (↑(x.W r*t)*cis (x.ψ r β-β)) * (z / x.model C.t x.n - 1) := by
    have h1 : (C.p:ℂ) * (-(x.model C.t x.n / C.h)) = x.W r * cis (x.ψ r β - β) :=
      scale_ratio hx hq hv ha β
    have h2 : ↑(x.W r*t)*cis (x.ψ r β-β) = ((C.p:ℂ) * (-(x.model C.t x.n / C.h))) * t := by
      rw [h1, Complex.ofReal_mul]; ring
    rw [h2, mul_sub, mul_one]
    have hn' := model_ne hx C.t x.n
    field_simp
  rw [heq, norm_mul, norm_mul, Complex.norm_real, cis_norm, mul_one,
    norm_of_nonneg (mul_nonneg (zero_le_one.trans hc.1) ht.1)]
  exact (mul_le_mul (mul_le_of_le_one_right (zero_le_one.trans hc.1) ht.2) hz
    (norm_nonneg _) (zero_le_one.trans hc.1)).trans hc.2.2

end Baker.Input

#print axioms Baker.Input.Scale.factor_gain
