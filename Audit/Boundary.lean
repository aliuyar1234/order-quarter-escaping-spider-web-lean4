module

public import Audit.Circles

/-! The two barriers. At 4R the value is larger than the entire target;
on the circle of radius R-R^0.94 about h, the increment from g(h) is
larger than six times the allowed crossing error. -/

@[expose] public noncomputable section

open Real

namespace Baker

def tolerance (D : ℕ) := exp (-((D:ℝ)^(0.79:ℝ)))

namespace Trial

variable {C : Trial} {x : Input} {a z b : ℂ} {N : ℕ} {g : ℂ → ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hd

theorem Placed.reach_small : C.reach ≤ C.R/2 := by
  rw [h.reach_eq]
  linarith [mul_le_mul_of_nonneg_left (h.gap_small hd) (zero_lt_one.trans h.one).le, h.one]

theorem Placed.tolerance_room :
    2 * C.p * C.gap + 3 * x.d * log C.R ≤ (C.D x : ℝ) ^ (0.79:ℝ) := by
  have hr := log_pos h.one
  have hn : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
  have hD := hn.trans_le (h.degree_bounds hd).1
  have h1 : C.p * C.gap ≤ exp (0.19 * log C.R) := by
    rw [gap, ← log_le_iff_le_exp (by positivity), log_mul hn.ne' (exp_pos _).ne', log_exp]
    linarith [(h.log_p hd).2]
  have h2 : x.d * log C.R ≤ exp (0.19 * log C.R) := by
    have hp := zero_lt_one.trans_le hd.one
    rw [← log_le_iff_le_exp (by positivity), log_mul hp.ne' hr.ne']
    linarith [h.log_r_small hd, log_le_sub_one_of_pos hp, h.r_d hd]
  apply le_trans (show _ ≤ 5 * exp (0.19 * log C.R) by linarith)
  rw [rpow_def_of_pos hD]
  apply exp_margin (by norm_num)
  linarith [log_le_log hn (h.degree_bounds hd).1, (h.log_p hd).1, h.r_large hd]

include hx

private theorem derivative_floor {v : ℝ} (hz : C.reach ≤ ‖z‖) (hz' : ‖z‖ ≤ 4*C.R)
    (hv : exp v ≤ ‖z-C.h‖/C.R) : exp (-x.L + C.p*v) ≤ ‖C.Q' x z‖ := by
  have hs := h.outer_factor hd (show ‖z‖ ≤ 5*C.R by linarith [h.one])
  have hr : 1/2 ≤ ‖C.right.val z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (C.right.val z)
    rw [norm_one, norm_sub_rev] at hh; linarith [narrow_small]
  have hl : exp v ^ C.p ≤ ‖C.left.val z‖ := by
    rw [left, Factor.val, norm_pow, norm_sub_rev, div_sub_one h.nz.1, norm_div]
    exact pow_le_pow_left₀ (exp_pos _).le hv _
  have ha : exp (-x.L) ≤ ‖x.a‖ := (le_log_iff_exp_le (norm_pos_iff.mpr hx.nz)).mp (abs_le.mp hx.lead).1
  have hh : 1 ≤ ∏ i, ‖z-x.roots i‖ := Finset.one_le_prod₀ fun i _ => (h.stride hd hx hz i).2
  rw [Q', Input.P', norm_mul, norm_mul, C.unit, one_mul, norm_mul, norm_mul, norm_prod,
    norm_mul, Complex.norm_natCast, exp_add, exp_natCast_mul]
  have h1 : 2*exp (-x.L) ≤ x.d*‖x.a‖*(∏ i, ‖z-x.roots i‖) :=
    (mul_le_mul (by linarith [hd.big]) ha (exp_pos _).le (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hh)
  exact le_trans (le_of_eq (by ring : _ = (2*exp (-x.L))*(exp v ^ C.p*(1/2))))
    (mul_le_mul h1 (mul_le_mul hl hr (by norm_num) (norm_nonneg _)) (by positivity) (by positivity))

include ho hp

theorem Perturb.critical_log : g C.h ≠ 0 ∧ 0.749*x.d*log C.R ≤ log ‖g C.h‖ ∧
    log ‖g C.h‖ ≤ 0.751*x.d*log C.R := by
  obtain ⟨hn, hl⟩ := log_relative (h.V₀_ne hd hx) (hp.critical_value h hd hx ho)
    (by linarith [narrow_small])
  obtain ⟨h1, h2⟩ := h.V₀_size hd hx
  exact ⟨hn, by constructor <;> linarith [(abs_le.mp hl).1, (abs_le.mp hl).2, narrow_small,
    mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le, h.r_large hd]⟩

private theorem increment {v : ℝ} (hz : C.reach ≤ ‖z‖) (hz' : ‖z‖ ≤ 4*C.R)
    (ha : ‖a‖ ≤ C.R) (ha' : C.R/2 ≤ ‖z-a‖) (hh : ‖1-(z-a)/(z-C.h)‖ ≤ 1/3)
    (hv : exp v ≤ ‖z-C.h‖/C.R) : exp (-x.L + C.p*v) ≤ ‖g z-g a‖ := by
  have hl := derivative_floor h hd hx hz hz' hv
  have hn := (exp_pos _).trans_le hl
  have hm := h.circle_good hd hx hz hz' ha hh
  have hr := zero_lt_one.trans h.one
  have hnz := (half_pos hr).trans_le ha'
  have hb : 4*C.R ≤ (C.out x 0 0).B := le_trans (by nlinarith [h.one, h.far hd]) ho.domain
  have he := (hp.chord_estimate h hm (norm_pos_iff.mp hn)
    (sub_ne_zero.mp (norm_pos_iff.mp hnz)) (by linarith) (hz'.trans hb)).1
  have hs : 300000/(C.p/2:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hm.pos]; linarith [h.p_big hd]
  rw [chord_one] at he
  have hu : 1/2 ≤ ‖(g z-g a)/(b*C.Q' x z*(z-a))*Pencil.tilt (C.pencil x a z)‖ := by
    have hh' := norm_sub_norm_le (1:ℂ) ((g z-g a)/(b*C.Q' x z*(z-a))*Pencil.tilt (C.pencil x a z))
    rw [norm_one, norm_sub_rev] at hh'; linarith
  rw [norm_mul, norm_div, norm_mul, norm_mul, hp.unit, one_mul, div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hn hnz)] at hu
  have hR : 20*C.p ≤ C.R := by
    have hpp : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
    rw [← log_le_log_iff (by positivity) hr, log_mul (by norm_num) hpp.ne']
    linarith [(h.log_p hd).2, h.r_large hd, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)]
  apply hl.trans
  apply le_of_mul_le_mul_right _ (show 0 < 5*(C.p:ℝ) by linarith [h.p_big hd])
  linarith [mul_le_mul_of_nonneg_left (show 10*(C.p:ℝ) ≤ ‖z-a‖ by linarith) hn.le,
    mul_le_mul_of_nonneg_left hm.high (norm_nonneg (g z-g a))]

theorem Perturb.outer_circle (hz : ‖z‖ = 4*C.R) : 2*‖g C.h‖ < ‖g z‖ := by
  have hr := zero_lt_one.trans h.one
  have hs : 3*C.R ≤ ‖z-C.h‖ := by
    have hh := norm_sub_norm_le z C.h
    change ‖z‖ - C.R ≤ _ at hh; linarith
  have hh : ‖1-(z-0)/(z-C.h)‖ ≤ 1/3 := by
    have hn : z-C.h ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [sub_zero, norm_sub_rev, div_sub_one hn, sub_sub_cancel, norm_div, div_le_iff₀ (by linarith)]
    change C.R ≤ _; linarith
  have hu : exp (1/2) ≤ ‖z-C.h‖/C.R := by
    rw [le_div_iff₀ hr]
    have he := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right he hr.le]
  have hi := increment h hd hx ho hp (by linarith [h.reach_small hd]) hz.le
    (by rw [norm_zero]; exact hr.le) (by rw [sub_zero]; linarith) hh hu
  rw [hp.zero, sub_zero] at hi
  obtain ⟨hn, _, hV⟩ := hp.critical_log h hd hx ho
  apply lt_of_lt_of_le _ hi
  rw [← log_lt_iff_lt_exp (mul_pos (by norm_num) (norm_pos_iff.mpr hn)),
    log_mul (by norm_num) (norm_ne_zero_iff.mpr hn), Input.L]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), h.r_large hd, hx.upper, h.r_big hd,
    h.x_room hd, mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le]

theorem Perturb.inner_circle (hz : ‖z-C.h‖ = C.R-C.reach) :
    6 * tolerance (C.D x) ≤ ‖g z / g C.h - 1‖ := by
  have hr := zero_lt_one.trans h.one
  have h1 := h.reach_small hd
  have h2 : 0 ≤ C.reach := (exp_pos _).le
  have hn : z-C.h ≠ 0 := norm_pos_iff.mp (by linarith)
  have h3 : C.reach ≤ ‖z‖ := by
    have hh := norm_sub_norm_le C.h z
    rw [norm_sub_rev] at hh; change C.R - ‖z‖ ≤ _ at hh; linarith
  have h4 : ‖z‖ ≤ 4*C.R := by
    have hh := norm_le_norm_sub_add z C.h
    change ‖z‖ ≤ _ + C.R at hh; linarith
  have hu : exp (-(2*C.gap)) ≤ ‖z-C.h‖/C.R := by
    rw [hz, h.reach_eq, sub_div, div_self hr.ne', mul_div_cancel_left₀ _ hr.ne',
      exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hh := h.gap_small hd
    have hg : 0 < C.gap := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (2*C.gap)) (show 0 ≤ 1-C.gap by linarith)]
  have hi := increment h hd hx ho hp h3 h4 (a := C.h) le_rfl (by linarith)
    (by rw [div_self hn, sub_self, norm_zero]; norm_num) hu
  obtain ⟨hv, _, hV⟩ := hp.critical_log h hd hx ho
  rw [div_sub_one hv, norm_div, le_div_iff₀ (norm_pos_iff.mpr hv), tolerance]
  apply le_trans _ hi
  rw [← log_le_iff_le_exp (mul_pos (by positivity) (norm_pos_iff.mpr hv)),
    log_mul (by positivity) (norm_ne_zero_iff.mpr hv), log_mul (by norm_num) (exp_pos _).ne', log_exp, Input.L]
  linarith [h.tolerance_room hd, h.r_big hd, hx.upper, h.r_large hd,
    mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

end Trial
end Baker

#print axioms Baker.Trial.Perturb.outer_circle
#print axioms Baker.Trial.Perturb.inner_circle
