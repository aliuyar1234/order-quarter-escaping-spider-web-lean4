module

public import Audit.Trap

/-! The second critical point. Adapted from the MIT-licensed #315
Spacing, Peak, Exit and Trap files. The new two roots can lie as far
out as R and the coefficient bound is now on the scale of log R. -/

@[expose] public noncomputable section

open Real Set Metric
namespace Baker.Trial

structure Wide (C : Trial) (x : Input) : Prop where
  big : 100 < x.d
  nz : x.a ≠ 0
  lead : |log ‖x.a‖| ≤ 3 * log C.R
  old : ∀ i, ‖x.roots i‖ ≤ C.R

variable {C : Trial} {x : Input} (h : C.Placed x) (hd : Large x.d) (hx : C.Wide x)

namespace Placed
include h hd hx

omit h hd in
theorem wide_prior_le (i : Fin (C.count x)) : ‖C.prior x i‖ ≤ C.R := by
  unfold prior
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hx.old j
  rw [Fin.append_right]; exact le_rfl

omit h hd in
theorem wide_shifts_le (i : Fin (C.count x)) : ‖C.shifts x i‖ ≤ C.R / ‖C.X‖ := by
  rw [shifts, norm_div]; exact div_le_div_of_nonneg_right (Placed.wide_prior_le hx i) (norm_nonneg _)

theorem wide_K_ne : C.K x ≠ 0 := by
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  have hd' : (x.d : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hd.one).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hd') hx.nz)
    (pow_ne_zero _ (div_ne_zero (by norm_num) h.nz.1))) (pow_ne_zero _ h.nz.2)

theorem wide_logK : log ‖C.K x‖ = log x.d + log ‖x.a‖ - C.p * log C.R +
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

theorem wide_logLead : log ‖C.lead x‖ = log x.d + log ‖x.a‖ - C.p * log C.R -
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
include h hd hx

theorem Placed.wide_peak_deriv (v : ℂ) :
    deriv (C.rescale x (C.Q x)) v = (∏ i, (v - C.shifts x i)) * (1-v)^C.m := by
  have hh := h.nz.1
  have hX := h.nz.2
  have eq (i : Fin (C.count x)) : C.X * v - C.prior x i = C.X * (v - C.shifts x i) := by
    rw [shifts, mul_sub, mul_div_cancel₀ _ hX]
  have prod : (∏ i, (C.X * v - C.prior x i)) = C.X^(C.count x) * ∏ i, (v - C.shifts x i) := by
    simp_rw [eq, Finset.prod_mul_distrib, Fin.prod_const]
  have pp : (∏ i, (C.X * v - C.prior x i)) = (∏ i, (C.X*v - x.roots i)) * (C.X*v - C.h)^C.p := by
    unfold prior count
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.prod_const]
  rw [pp] at prod
  rw [C.rescale_deriv x (C.polynomial x).1, (C.polynomial x).2.2, div_eq_iff (h.wide_K_ne hd hx)]
  unfold Q' K Input.P' Factor.val left right
  rw [mul_div_cancel_left₀ _ hX, show 1 - C.X * v / C.h = (-1 / C.h) * (C.X * v - C.h) by
    field_simp; ring, mul_pow, pow_succ]
  linear_combination (norm := ring) C.rot * x.d * x.a * (-1/C.h)^C.p * C.X * (1-v)^C.m * prod

theorem Placed.wide_peak_bound (z : ℂ) : ‖deriv (C.rescale x (C.Q x)) z‖ ≤
    (‖z‖ + 0.001)^(C.count x) * ‖1-z‖^C.m := by
  rw [h.wide_peak_deriv hd hx, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (prod_bound _ _ (fun i =>
    (Placed.wide_shifts_le hx i).trans (h.tiny hd).1)) (by positivity)

theorem Placed.wide_peak_radial {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ‖deriv (C.rescale x (C.Q x)) v‖ ≤ (v + 0.001)^(C.count x) := by
  apply le_trans (h.wide_peak_bound hd hx _)
  rw [Complex.norm_real, norm_of_nonneg hv.1, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr hv.2)]
  have := hv.1
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith [hv.2]) (by linarith))

theorem Placed.wide_peak_positive {v : ℝ} (hv : v ∈ Icc (0.5:ℝ) 1) :
    0.5 * v^(C.count x) * (1-v)^C.m ≤ (deriv (C.rescale x (C.Q x)) v).re := by
  have hp : 0 < v := by linarith [hv.1]
  have hm : C.count x * (C.R / ‖C.X‖ / ‖(v : ℂ)‖) ≤ (0.01:ℝ) := by
    rw [Complex.norm_real, norm_of_nonneg hp.le, ← mul_div_assoc, div_le_iff₀ hp]
    linarith [(h.tiny hd).2, hv.1]
  have he := root_error (C.shifts x) (Complex.ofReal_ne_zero.mpr hp.ne')
    (div_nonneg (zero_lt_one.trans h.one).le (norm_nonneg _)) (Placed.wide_shifts_le hx) hm (by norm_num)
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.div_ofReal_re] at hh
  rw [h.wide_peak_deriv hd hx, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.mul_re]; simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hp _)).mp (by linarith))
    (pow_nonneg (sub_nonneg.mpr hv.2) _)

theorem Placed.wide_peak_height {v : ℝ} (hv : v ∈ Ioo (0.9:ℝ) 0.91) :
    exp (-0.2 * C.p) ≤ (deriv (C.rescale x (C.Q x)) v).re := by
  have h1 : exp (-0.13) ≤ v := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    nlinarith [hv.1, add_one_le_exp 0.13]
  have h2 : exp (-12) ≤ 1-v := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    nlinarith [hv.2, add_one_le_exp 12]
  have h3 : exp (-1) ≤ 0.5 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp 1]
  refine le_trans ?_ (h.wide_peak_positive hd hx (v := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  calc
    _ ≤ exp (-1 + C.count x * (-0.13) + C.m * (-12)) :=
      exp_le_exp.mpr (by linarith [(h.count_bounds hd).2, C.m_bounds.2, h.p_big hd])
    _ ≤ _ := by
      rw [exp_add, exp_add, exp_natCast_mul, exp_natCast_mul]
      have := (exp_pos _).trans_le h1
      gcongr

theorem Placed.wide_peak_real : exp (-0.25 * C.p) ≤ (C.Y x / C.K x).re ∧
    ‖C.Y x / C.K x‖ ≤ exp (2 * C.p) := by
  let F := C.rescale x (C.Q x)
  have hf : Differentiable ℂ F := C.rescale_diff x (C.polynomial x).1
  have h0 : F 0 = 0 := by simp [F, rescale, (C.polynomial x).2.1]
  have he : F 1 = C.Y x / C.K x := by simp [F, rescale, Y]
  rw [← he]
  have upper (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : ‖F r‖ ≤ exp (C.count x * (r - 0.999)) := by
    have hh := along hf (M := exp (C.count x * (r - 0.999))) hr (fun t ht =>
      (h.wide_peak_radial hd hx ⟨ht.1, ht.2.trans hr'⟩).trans
        (pow_exp (by linarith [ht.1]) (by linarith [ht.2]) _))
    rw [Complex.ofReal_zero, h0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right (exp_pos _).le hr')
  constructor
  · have hr {a b : ℝ} (ha : 0.5 ≤ a) (hab : a < b) (hb : b ≤ 1) : (F a).re ≤ (F b).re := by
      have hh := rise hf (M := 0) hab (fun t ht => le_trans
        (by have := ha.trans ht.1.le; have := sub_nonneg.mpr (ht.2.le.trans hb); positivity)
        (h.wide_peak_positive hd hx ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩))
      linarith
    have h1 := hr (a := 0.5) (b := 0.9) le_rfl (by norm_num) (by norm_num)
    have h2 := rise hf (M := exp (-0.2 * C.p)) (by norm_num : (0.9:ℝ) < 0.91)
      (fun _ hv => h.wide_peak_height hd hx hv)
    have h3 := hr (a := 0.91) (b := 1) (by norm_num) (by norm_num) le_rfl
    rw [Complex.ofReal_one] at h3
    have small := (upper 0.5 (by norm_num) (by norm_num)).trans (exp_le_exp.mpr
      (show (C.count x : ℝ) * (0.5 - 0.999) ≤ -0.25 * C.p by linarith [(h.count_bounds hd).1, h.p_big hd]))
    have gap := exp_margin (a := -0.25 * C.p) (b := -0.2 * C.p) (by norm_num : (0:ℝ) < 200)
      (by linarith [h.p_big hd])
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans small)).1]
  · have hh := upper 1 zero_le_one le_rfl
    rw [Complex.ofReal_one] at hh
    exact hh.trans (exp_le_exp.mpr (by linarith [(h.count_bounds hd).2, h.p_big hd]))

theorem Placed.wide_peak_size : exp (-0.25 * C.p) ≤ ‖C.Y x / C.K x‖ ∧
    ‖C.Y x / C.K x‖ ≤ exp (2 * C.p) := by
  obtain ⟨hl, hu⟩ := h.wide_peak_real hd hx
  exact ⟨hl.trans (Complex.re_le_norm _), hu⟩

theorem Placed.wide_logY : C.p * (log ‖C.X‖ - 1.01 * log C.R) ≤ log ‖C.Y x‖ ∧
    log ‖C.Y x‖ ≤ C.D x * log ‖C.X‖ := by
  obtain ⟨hlo, hhi⟩ := h.wide_peak_size hd hx
  have hp := (exp_pos _).trans_le hlo
  have hk := norm_pos_iff.mpr (h.wide_K_ne hd hx)
  have hy : C.Y x ≠ 0 := fun he => (norm_pos_iff.mp hp) (by simp [he])
  rw [← le_log_iff_exp_le hp, norm_div, log_div (norm_pos_iff.mpr hy).ne' hk.ne', h.wide_logK hd hx] at hlo
  rw [← log_le_iff_le_exp hp, norm_div, log_div (norm_pos_iff.mpr hy).ne' hk.ne', h.wide_logK hd hx] at hhi
  have hR := h.r_large hd
  have hX : 0 ≤ log ‖C.X‖ := by linarith [h.logX]
  have h1 : log C.R ≤ C.p := by
    linarith [h.x_room hd, mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le]
  have h2 := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) C.p)
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.d) hX
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) C.m) hX
  rw [C.degree x (by have := hx.big; omega), Nat.cast_add, Nat.cast_add]
  constructor <;> linarith [h.r_big hd, mul_le_mul_of_nonneg_right (h.p_big hd) (log_pos h.one).le, (abs_le.mp hx.lead).1,
    (abs_le.mp hx.lead).2, hd.logLo, log_le_sub_one_of_pos (zero_lt_one.trans_le hd.one), h.d_p hd]

theorem Placed.wide_output (hX : log ‖C.X‖ ≤ 20000 * x.d * log C.R) : C.Output x := by
  obtain ⟨hl, hu⟩ := h.wide_logY hd hx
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
  · rw [h.wide_logLead hd hx, abs_le]
    constructor <;> linarith [h.r_big hd, mul_le_mul_of_nonneg_right (h.p_big hd) (log_pos h.one).le, (abs_le.mp hx.lead).1, (abs_le.mp hx.lead).2,
      log_nonneg hD, log_le_sub_one_of_pos (zero_lt_one.trans_le hD), hd.logLo, hb.2,
      log_le_sub_one_of_pos (zero_lt_one.trans_le hd.one), h.d_p hd]
  exact (log_le_iff_le_exp (norm_pos_iff.mpr h.nz.2)).mp (by linarith)

variable {g : ℂ → ℂ} {b : ℂ} (ho : C.Output x)
include ho
theorem Perturb.wide_center (hp : C.Perturb x g b) :
    ‖(g C.X - C.exit x b) / C.K x‖ ≤ exp (-10 * C.p) := by
  let P := C.rescale x (C.Q x)
  let F := C.rescale x g
  let A := fun t => F t - b * P t
  have hP : Differentiable ℂ P := C.rescale_diff x (C.polynomial x).1
  have hF : Differentiable ℂ F := C.rescale_diff x hp.entire
  have hdA (t) : HasDerivAt A (deriv F t - b * deriv P t) t :=
    (hF t).hasDerivAt.sub ((hP t).hasDerivAt.const_mul b)
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv A t‖ ≤ exp (-10 * C.p) := by
    obtain ⟨e, he, heq⟩ := hp.normalized h hd ho (v := t)
      (by rw [Complex.norm_real, norm_of_nonneg ht.1]; linarith [ht.2])
    change deriv F t = b * deriv P t * (1+e) at heq
    rw [(hdA t).deriv, heq, mul_one_add, add_sub_cancel_left, norm_mul, norm_mul, hp.unit, one_mul]
    have hq := (h.wide_peak_radial hd hx ht).trans (pow_exp (b := 1)
      (by linarith [ht.1]) (by linarith [ht.2]) _)
    exact (mul_le_mul hq he (norm_nonneg _) (exp_pos _).le).trans
      (by rw [← exp_add, exp_le_exp]; linarith [(h.count_bounds hd).2, h.p_big hd])
  have hh := along (fun t => (hdA t).differentiableAt) zero_le_one ha
  have h0 : A 0 = 0 := by simp [A, F, P, rescale, hp.zero, (C.polynomial x).2.1]
  have h1 : A 1 = (g C.X - C.exit x b) / C.K x := by
    simp [A, F, P, rescale, exit, Y, sub_div, mul_div_assoc]
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, h0, h1, sub_zero, mul_one] using hh

theorem Perturb.wide_variation (hp : C.Perturb x g b) {v : ℂ} (hv : ‖v-1‖ ≤ narrow) :
    ‖(g (C.X * v) - g C.X) / C.K x‖ ≤ exp (-10 * C.p) := by
  have hb (w : ℂ) (hw : w ∈ closedBall (1:ℂ) narrow) :
      ‖deriv (C.rescale x g) w‖ ≤ exp (-10 * C.p) := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h2 : ‖w‖ ≤ 2 := by
      have := norm_sub_norm_le w 1; rw [norm_one] at this; linarith [narrow_small]
    obtain ⟨e, he, heq⟩ := hp.normalized h hd ho h2
    rw [heq, norm_mul, norm_mul, hp.unit, one_mul]
    have h3 : ‖1+e‖ ≤ 2 := by
      have := norm_add_le (1:ℂ) e; rw [norm_one] at this
      linarith [exp_le_one_iff.mpr (show -10 * (C.p:ℝ) ≤ 0 by have := h.p_big hd; linarith),
        exp_le_one_iff.mpr (show -20 * (C.p:ℝ) ≤ 0 by have := h.p_big hd; linarith)]
    have h4 := (h.wide_peak_bound hd hx w).trans (mul_le_mul
      (pow_exp (b := 2) (by positivity) (by linarith) _)
      (pow_le_pow_left₀ (norm_nonneg _) (by rwa [norm_sub_rev] : ‖1-w‖ ≤ narrow) _)
      (by positivity) (exp_pos _).le)
    apply le_trans (mul_le_mul h4 h3 (norm_nonneg _) (mul_nonneg (exp_pos _).le (pow_nonneg narrow_pos.le _)))
    rw [narrow, ← exp_natCast_mul, ← exp_add, mul_comm]
    exact exp_margin (by norm_num) (by linarith [(h.count_bounds hd).2, h.m_p hd, h.p_big hd])
  have hF := C.rescale_diff x hp.entire
  have hi := (convex_closedBall (1:ℂ) narrow).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hF t) hb (mem_closedBall_self narrow_pos.le) (by rwa [mem_closedBall, dist_eq_norm] :
      v ∈ closedBall (1:ℂ) narrow)
  rw [rescale, rescale, mul_one, ← sub_div] at hi
  exact hi.trans (mul_le_of_le_one_right (exp_pos _).le (by linarith [narrow_small]))

theorem Perturb.wide_trap (hp : C.Perturb x g b) {z : ℂ} (hz : ‖z / C.X - 1‖ ≤ narrow) :
    g z ∈ disk (C.exit x b) (C.D x) := by
  have hv := hp.wide_variation h hd hx ho hz
  rw [mul_div_cancel₀ _ h.nz.2] at hv
  have hc := hp.wide_center h hd hx ho
  have he := (norm_add_le ((g z - g C.X) / C.K x) ((g C.X - C.exit x b) / C.K x)).trans (add_le_add hv hc)
  rw [← add_div, sub_add_sub_cancel, norm_div] at he
  have hD := (h.degree_bounds hd).2
  have h1 : 1 ≤ (C.D x : ℝ) := by linarith [(h.degree_bounds hd).1, h.p_big hd]
  have h2 := rpow_le_self_of_one_le h1 (by norm_num : (0.95:ℝ) ≤ 1)
  have h3 : exp (-10 * C.p) + exp (-10 * C.p) < exp (-0.25 * C.p) * epsilon (C.D x) := by
    rw [epsilon, ← exp_add]
    linarith [exp_margin (a := -10*C.p) (b := -0.25*C.p + -((C.D x:ℝ) ^ (0.95:ℝ)))
      (by norm_num : (0:ℝ) < 3) (by linarith [h.p_big hd]), exp_pos (-10*C.p)]
  have hl := (h.wide_peak_size hd hx).1
  rw [norm_div] at hl
  have hh := he.trans_lt (h3.trans_le (mul_le_mul_of_nonneg_right hl (exp_pos _).le))
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (norm_pos_iff.mpr (h.wide_K_ne hd hx))] at hh
  rwa [disk, mem_ball, dist_eq_norm, hp.exit_norm]

end Baker.Trial
#print axioms Baker.Trial.Perturb.wide_trap
