module

public import Audit.Window

/-! Size and phase of the center used to solve X = Q^[n+1](λy).
The whole search disk admits all the output and perturbation estimates. -/

@[expose] public section

open Real

namespace Baker

theorem log_relative {z a : ℂ} (ha : a ≠ 0) {δ : ℝ} (hz : ‖z/a-1‖ ≤ δ) (hδ : δ ≤ 1/2) :
    z ≠ 0 ∧ |log ‖z‖ - log ‖a‖| ≤ 2*δ := by
  obtain ⟨hn, hl⟩ := log_near_one hz hδ
  have hn' := Complex.slitPlane_ne_zero hn
  have hp : z ≠ 0 := by rintro rfl; simp at hn'
  have hh := (Complex.abs_re_le_norm _).trans hl
  rw [Complex.log_re, norm_div, log_div (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at hh
  exact ⟨hp, hh⟩

namespace Input

variable {x : Input} {r β : ℝ} {N : ℕ} {v X : ℂ} (hs : x.Scale r) (hx : x.Legal N)
  (hd : Large x.d) (hk : x.active)

include hs hx hd hk

theorem Scale.boost_pos : 0 < x.boost r := by
  unfold boost
  split
  · exact zero_lt_one
  next he =>
    have hw := zero_lt_one.trans_le (hs.W_cost hx hd (not_lt.mp he) (hk.resolve_left he)).1
    have hp := zero_lt_one.trans_le hd.one
    positivity

theorem Scale.aim_ne (v : ℂ) (β : ℝ) : x.aim r v β ≠ 0 :=
  mul_ne_zero (mul_ne_zero (model_ne hx _ _) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (hs.boost_pos hx hd hk).ne')

theorem Scale.log_aim (v : ℂ) (β : ℝ) :
    log ‖x.aim r v β‖ = x.u (x.n+1) + log (x.boost r) := by
  have hb := hs.boost_pos hx hd hk
  rw [aim, norm_mul, norm_mul, model_norm hx, cis_norm, mul_one, Complex.norm_real,
    norm_of_nonneg hb.le, log_mul (exp_pos _).ne' hb.ne', log_exp]

theorem Scale.second_window (he : x.E ≤ 1.22) (v : ℂ) (β : ℝ) :
    2500*x.d*r ≤ log ‖x.aim r v β‖ ∧ log ‖x.aim r v β‖ ≤ 11000*x.d*r := by
  have hq := hk.resolve_left (not_lt.mpr he)
  obtain ⟨hl, hu⟩ := hs.W_range hx hd he hq
  have hw := zero_lt_one.trans_le (hs.W_cost hx hd he hq).1
  have hp := zero_lt_one.trans_le hd.one
  have hr := (exp_pos _).trans_le (hs.lower hx hd)
  have hb := log_le_sub_one_of_pos (half_pos hw)
  rw [log_div hw.ne' (by norm_num)] at hb
  rw [hs.log_aim hx hd hk, boost, ite_eq_right (not_lt.mpr he), log_mul (by positivity) (exp_pos _).ne',
    log_div hp.ne' hw.ne', log_exp]
  constructor
  · linarith [hx.u_ge (x.n+1), hx.L_pos, hd.logLo, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [hx.u_succ]
  linarith [mul_le_mul_of_nonneg_left (hs.middle he hq).2.2 hp.le, (abs_le.mp hx.lead).2,
    hx.upper, hs.room hx hd, hs.room_d hx hd, mul_le_mul_of_nonneg_right hd.one hr.le,
    log_le_sub_one_of_pos hp, log_nonneg (hs.W_cost hx hd he hq).1]

theorem Scale.aim_window (v : ℂ) (β : ℝ) :
    89*r ≤ log ‖x.aim r v β‖ ∧ log ‖x.aim r v β‖ ≤ 11000*x.d*r := by
  have hr := (exp_pos _).trans_le (hs.lower hx hd)
  have hm := mul_le_mul_of_nonneg_right hd.one hr.le
  rcases lt_or_ge 1.22 x.E with he | he
  · rw [hs.log_aim hx hd hk, boost, ite_eq_left he, log_one, add_zero]
    exact ⟨(hs.first_window hx hd he).2.1, by linarith [(hs.first_window hx hd he).2.2.2]⟩
  obtain ⟨hl, hu⟩ := hs.second_window hx hd hk he v β
  exact ⟨by linarith, hu⟩

theorem Scale.offer (hv : ‖v‖ = 1) (hβ : |β| ≤ 0.3/x.d) (hX : ‖X/x.aim r v β-1‖ ≤ 1/10) :
    (x.trial r v β X).Placed x ∧ x.Scale (log (x.trial r v β X).R) ∧
      (x.trial r v β X).Output x := by
  obtain ⟨hn, hl⟩ := log_relative (hs.aim_ne hx hd hk v β) hX (by norm_num)
  obtain ⟨h1, h2⟩ := hs.aim_window hx hd hk v β
  have hr : 1000 ≤ r := by linarith [hd.one, hs.room_d hx hd]
  have hm : (exp r)^70 ≤ ‖X‖ := by
    rw [← log_le_log_iff (by positivity) (norm_pos_iff.mpr hn), log_pow, log_exp]
    push_cast; linarith [(abs_le.mp hl).1]
  obtain ⟨hc, hs'⟩ := place hx hs hd hv hβ hm
  refine ⟨hc, hs', hc.output hd hx ?_⟩
  rw [x.trial_norm hv, log_exp]
  change log ‖X‖ ≤ _
  linarith [(abs_le.mp hl).2, mul_le_mul_of_nonneg_right hd.one (by linarith : 0 ≤ r)]

theorem Scale.twist_eq (β : ℝ) : x.d * x.ψ r β + x.twist r β = x.φ := by
  have hp := zero_lt_one.trans_le hd.one
  unfold twist ψ
  split
  · exact (add_zero _).trans (mul_div_cancel₀ _ hp.ne')
  next he =>
    have hq := hk.resolve_left he
    have hw := zero_lt_one.trans_le (hs.W_cost hx hd (not_lt.mp he) hq).1
    rw [ite_eq_left hq]; field_simp; ring

theorem Scale.aim_phase (hv : ‖v‖ = 1) (ha : x.a * v ^ x.d = v * ‖x.a‖) (β : ℝ) :
    x.aim r v β = cis (x.turn v (x.ψ r β)) * v * cis x.φ * ‖x.aim r v β‖ := by
  let t := x.turn v (x.ψ r β)
  have hm : x.model t x.n ^ x.d = (v * exp (x.u x.n) * cis (x.ψ r β)) ^ x.d := by
    rcases Nat.eq_zero_or_pos x.q with hq | hq
    · rw [n, hq, Nat.add_zero, show x.model t x.k = _ from phase_k hx hv (x.ψ r β),
        hq, angle, S, zero_mul, sub_zero, pow_zero, div_one, neg_mul, hx.even.neg_pow]
    rw [n, show x.model t (x.k+x.q) = _ from phase_after hx hv ha (x.ψ r β) hq le_rfl,
      Nat.sub_self, angle, S, zero_mul, sub_zero, pow_zero, div_one]
  rw [aim, norm_mul, norm_mul, model_norm hx, cis_norm, mul_one, Complex.norm_real,
    norm_of_nonneg (hs.boost_pos hx hd hk).le, radius_succ hx, model, hm, mul_pow, mul_pow,
    cis_pow, ← hs.twist_eq hx hd hk β, cis_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_assoc (cis t) x.a, mul_assoc (v^x.d), ← mul_assoc x.a, ha]
  ring

end Input
end Baker
