module

public import Audit.Profile

/-! A convex flat region for the terminal step. In the coordinate v=z/h
we use the disk about 1 of radius 1−R⁻⁰·²³. It contains the entire incoming
tube at time k as well as the radial excursion of the model center. -/

@[expose] public noncomputable section

open Real Set Metric

namespace Baker.Trial

def margin (C : Trial) := exp (-0.23 * log C.R)

def flat (C : Trial) (z : ℂ) := ‖z / C.h - 1‖ ≤ 1 - C.margin

theorem margin_pos (C : Trial) : 0 < C.margin := exp_pos _

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x)

include h hd

theorem Placed.flat_gap : 10 * x.d * log C.R ≤ C.p * C.margin := by
  have hr := log_pos h.one
  have hp : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
  have hd' := zero_lt_one.trans_le hd.one
  rw [margin, ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) hr.ne',
    log_mul (by norm_num) hd'.ne', log_mul hp.ne' (exp_pos _).ne', log_exp]
  linarith [h.r_d hd, h.log_r_small hd, h.r_large hd, (h.log_p hd).1,
    log_le_sub_one_of_pos hd', log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem Placed.in_flat {z a : ℂ} {s : ℝ} (hs : -0.225 * log C.R ≤ s) (hs' : s ≤ 0)
    (ha : a = C.h * exp s) (hz : ‖z / a - 1‖ ≤ tube x.d) : C.flat z := by
  have hl : 2*C.margin ≤ exp s := by
    unfold margin
    exact exp_margin (by norm_num) (by linarith [h.r_large hd])
  have hu := exp_le_one_iff.mpr hs'
  have hm := exp_pos s
  have hn := h.nz.1
  have hp := Complex.ofReal_ne_zero.mpr hm.ne'
  have he : z/C.h - 1 = (z/a-1) * (exp s : ℂ) + ((exp s : ℂ)-1) := by
    rw [ha]; field_simp; ring
  unfold flat
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, norm_of_nonneg hm.le, norm_sub_rev (exp s:ℂ) 1,
    show (1:ℂ) - exp s = ↑(1 - exp s) by simp, Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr hu)]
  have hh := mul_le_mul_of_nonneg_right (hz.trans (Input.Legal.tube_small hd)) hm.le
  linarith

include hx ho

theorem Perturb.on_flat (hp : C.Perturb x g b) {v : ℂ} (hv : ‖v-1‖ ≤ 1-C.margin) :
    ‖deriv (C.profile x g) v‖ ≤ exp (-(x.d:ℝ) * log C.R) := by
  have hv' : ‖v‖ ≤ 2 := by
    have := norm_sub_norm_le v 1; rw [norm_one] at this; linarith [C.margin_pos]
  obtain ⟨e, he, eq⟩ := hp.profile_estimate h hd hx ho (by linarith : ‖v‖ ≤ 5)
  have hi : ‖1+e‖ ≤ 2 := by
    have := norm_add_le (1:ℂ) e; rw [norm_one] at this; linarith [narrow_small]
  have hm := prod_bound _ v (h.off hd hx)
  have h1 := exp_le_one_iff.mpr (show -0.75 * log C.R ≤ 0 by linarith [h.r_large hd])
  have hb := hm.trans (pow_exp (b := 2) (by positivity) (by linarith) _)
  rw [norm_sub_rev] at hv
  have hc := pow_exp (norm_nonneg _) (show ‖1-v‖ ≤ 1 + -C.margin from hv) C.p
  rw [← norm_pow] at hc
  rw [eq, norm_mul, norm_mul]
  apply le_trans (mul_le_mul (mul_le_mul hi hb (norm_nonneg _) (by norm_num)) hc (norm_nonneg _)
    (by positivity))
  rw [mul_assoc, ← exp_add, mul_neg, Nat.cast_sub (by exact_mod_cast hd.one : 1 ≤ x.d), Nat.cast_one]
  apply exp_margin (by norm_num)
  linarith [h.flat_gap hd, hd.one,
    mul_le_mul_of_nonneg_left (h.r_large hd) (Nat.cast_nonneg (α := ℝ) x.d)]

theorem Perturb.flatten (hp : C.Perturb x g b) {z : ℂ} (hz : C.flat z) :
    ‖g z / C.V₀ x - 1‖ ≤ narrow := by
  have pos : 0 ≤ 1-C.margin := (norm_nonneg _).trans hz
  have hz' : z/C.h ∈ closedBall (1:ℂ) (1-C.margin) := by rw [mem_closedBall, dist_eq_norm]; exact hz
  have hh := (convex_closedBall (1:ℂ) (1-C.margin)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => C.profile_diff x hp.entire t)
    (fun t ht => hp.on_flat h hd hx ho (v := t) (by rwa [mem_closedBall, dist_eq_norm] at ht))
    (mem_closedBall_self pos) hz'
  have hm := h.mass_pos hd
  have hi := hh.trans (mul_le_of_le_one_right (exp_pos _).le (le_trans hz (by linarith [C.margin_pos])))
  rw [profile, profile, mul_div_cancel₀ _ h.nz.1, mul_one] at hi
  have hu : exp (-(x.d:ℝ) * log C.R) ≤ narrow/2 * mass (x.d-1) C.p 1 := by
    rw [narrow, ← log_le_log_iff (exp_pos _) (by positivity), log_exp,
      log_mul (by positivity) hm.ne', log_div (exp_pos _).ne' (by norm_num), log_exp]
    linarith [(h.log_mass hd).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), hd.big,
      mul_le_mul_of_nonneg_left (h.r_large hd) (Nat.cast_nonneg (α := ℝ) x.d)]
  have hv : ‖g z / C.V₀ x - g C.h / C.V₀ x‖ ≤ narrow/2 := by
    rw [V₀, ← div_div, ← div_div (g C.h), ← sub_div, norm_div, Complex.norm_real,
      norm_of_nonneg hm.le, div_le_iff₀ hm]
    exact hi.trans hu
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g C.h / C.V₀ x) _).trans
    (by linarith [hp.critical_value h hd hx ho, narrow_pos])

end Baker.Trial

#print axioms Baker.Trial.Perturb.flatten
