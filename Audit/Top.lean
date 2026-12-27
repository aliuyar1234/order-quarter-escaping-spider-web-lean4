module

public import Audit.Upper

/-! The top displacement starts at g(X), whereas the request starts at
bY. Outside the half disk the cone prevents a cut crossing. Farther out
the absolute angle estimate alone gives the required accuracy. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

theorem eta_small {d : ℕ} (hd : Large d) : eta d ≤ 1e-10 := by
  apply le_trans (below_narrow ?_) (by linarith [narrow_precise])
  exact le_trans (by linarith [hd.enormous] : 100001000 ≤ (d:ℝ)^(0.02:ℝ))
    (rpow_le_rpow_of_exponent_le hd.one (by norm_num))

theorem bend {d : ℕ} (hd : Large d) {A b w : ℂ} (hb : ‖b-1‖ ≤ eta d)
    (hw : ‖w‖ ≤ epsilon d/1000) (ha : |A.im| ≤ eta d)
    (he : epsilon d/2 ≤ ‖Complex.exp A-1‖) (hc : |A.im| ≤ 20*A.re) :
    0 < (b*(Complex.exp A-1)-w).re ∧ Directed d (b*(Complex.exp A-1)-w) := by
  let r := exp A.re
  let z := Complex.exp A-1
  let v := b*z-w
  have hη : 0 < eta d := exp_pos _
  have hε : 0 < epsilon d := exp_pos _
  have hs := eta_small hd
  have hr : 1 ≤ r := one_le_exp_iff.mpr (by linarith [abs_nonneg A.im])
  have hh : r*|A.im| ≤ 21*(r-1) := by
    linarith [add_one_le_exp A.re, mul_le_mul_of_nonneg_left (show |A.im| ≤ 1 by linarith)
      (sub_nonneg.mpr hr)]
  have h₁ : ‖z-↑(r-1:ℝ)‖ ≤ 2 * |A.im| * r := by
    have hu := Complex.norm_exp_sub_one_le (x := A.im*Complex.I) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]; linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hu
    have eq : Complex.exp A = Complex.exp (A.im*Complex.I)*↑r := by
      rw [show r = _ from rfl, Complex.ofReal_exp, ← Complex.exp_add, add_comm, Complex.re_add_im]
    unfold z
    rw [eq, Complex.ofReal_sub, Complex.ofReal_one, sub_sub_sub_cancel_right,
      ← sub_one_mul, norm_mul, Complex.norm_real, norm_of_nonneg (zero_le_one.trans hr)]
    exact mul_le_mul_of_nonneg_right hu (zero_le_one.trans hr)
  have hz : ‖z‖ ≤ 43*(r-1) := by
    have hu := norm_le_norm_sub_add z (↑(r-1:ℝ):ℂ)
    rw [Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr hr)] at hu; linarith
  have hl : 0.9*(r-1) ≤ z.re := by
    have h₂ := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := A.im)) (zero_le_one.trans hr)
    have h₃ := mul_le_mul_of_nonneg_left (show |A.im| ≤ 0.001 by linarith)
      (mul_nonneg (zero_le_one.trans hr) (abs_nonneg A.im))
    rw [mul_assoc, ← sq, sq_abs] at h₃
    rw [show z = _ from rfl, Complex.sub_re, Complex.one_re, Complex.exp_re]; linarith
  have hv : ‖v-z‖ ≤ eta d*‖z‖+‖w‖ := by
    rw [show v-z = (b-1)*z-w by unfold v; ring]
    apply (norm_sub_le _ _).trans; rw [norm_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) _
  have ht : ‖v-z‖ ≤ 0.003*‖z‖ := by linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg z)]
  constructor
  · have hi := (Complex.abs_re_le_norm _).trans ht
    rw [Complex.sub_re] at hi; change 0 < v.re; linarith [abs_le.mp hi]
  intro hlarge
  have h₄ : 4 ≤ ‖z‖ := by change 5 ≤ ‖v‖ at hlarge; linarith [norm_le_norm_sub_add v z]
  have h₅ : ‖z‖ ≤ r+1 := by
    apply (norm_sub_le _ _).trans; rw [Complex.norm_exp, norm_one]
  have hp : 0 < r-1 := by linarith
  have h₆ : ‖v/(↑(r-1:ℝ):ℂ)-1‖ ≤ 10*eta d := by
    rw [div_sub_one (Complex.ofReal_ne_zero.mpr hp.ne'), norm_div, Complex.norm_real,
      norm_of_nonneg hp.le, div_le_iff₀ hp]
    apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
    have he' : epsilon d ≤ eta d := exp_le_exp.mpr
      (neg_le_neg (rpow_le_rpow_of_exponent_le hd.one (by norm_num)))
    linarith [mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 2*(r-1) by linarith) hη.le,
      mul_le_mul_of_nonneg_right ha (zero_le_one.trans hr),
      mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ r by linarith) hη.le]
  have hi := (Complex.abs_im_le_norm _).trans (log_near_one h₆ (by linarith)).2
  rw [Complex.log_im, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_ofReal _ (inv_pos.mpr hp)] at hi
  change |(Complex.log v).im| ≤ _; rw [Complex.log_im]; linarith

namespace Trial

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hd hx ho hp in
theorem Perturb.recenter : ‖(g C.X-C.exit x b)/C.Y x‖ ≤ epsilon (C.D x)/1000 := by
  have hD := (h.degree_bounds hd).2
  have h₁ := rpow_le_self_of_one_le (hd.one.trans (Nat.cast_le.mpr (C.increases x)))
    (by norm_num : (0.95:ℝ) ≤ 1)
  have h₂ : exp (-10*C.p) ≤ epsilon (C.D x)/1000*exp (-0.25*C.p) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm, epsilon, ← exp_add]
    exact exp_margin (by norm_num) (by linarith [h.p_big hd])
  rw [← div_div_div_cancel_right₀ (h.K_ne hd hx), norm_div,
    div_le_iff₀ ((exp_pos _).trans_le (h.peak_size hd hx).1)]
  exact (hp.center h hd hx ho).trans (h₂.trans (mul_le_mul_of_nonneg_left (h.peak_size hd hx).1
    (div_nonneg (exp_pos _).le (by norm_num))))

end Trial
end Baker
