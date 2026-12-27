module

public import Audit.Hill
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The normalized derivative on |z| ≤ 5R. The X factor and the full
perturbation are bounded before using the translated beta majorant at h. -/

@[expose] public section

open Real Set

namespace Baker

theorem pow_error {z : ℂ} {a : ℝ} {n : ℕ} (hz : n * ‖z‖ ≤ a) (ha : a ≤ 1) :
    ‖(1-z)^n - 1‖ ≤ 2*a := by
  have h := Finset.univ.norm_prod_one_add_sub_one_le (fun _ : Fin n => -z)
  simp only [← sub_eq_add_neg, Fin.prod_const, Fin.sum_const, nsmul_eq_mul, norm_neg] at h
  have hp : 0 ≤ a := le_trans (by positivity) hz
  have hh := (abs_le.mp (abs_exp_sub_one_le (by rwa [abs_of_nonneg hp] : |a| ≤ 1))).2
  rw [abs_of_nonneg hp] at hh
  linarith [exp_le_exp.mpr hz]

namespace Trial

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x)

theorem profile_diff (C : Trial) (x : Input) (hg : Differentiable ℂ g) :
    Differentiable ℂ (C.profile x g) := by unfold profile; fun_prop

theorem profile_deriv (C : Trial) (x : Input) (hg : Differentiable ℂ g) (v : ℂ) :
    deriv (C.profile x g) v = deriv g (C.h * v) * C.h / C.basis x := by
  have hh := (((hg (C.h * v)).hasDerivAt.comp v ((hasDerivAt_id' v).const_mul C.h)).div_const
    (C.basis x)).deriv
  rw [mul_one] at hh; exact hh

include h hd

theorem Placed.offset_cost : (↑(x.d - 1 + C.p + 1) : ℝ) * exp (-0.75*log C.R) ≤ narrow/1000 := by
  have ha : (↑(x.d - 1 + C.p + 1) : ℝ) ≤ 2 * C.p := by
    change ((C.count x + 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one]; linarith [(h.count_bounds hd).2, h.p_big hd]
  apply le_trans (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
  apply le_trans _ (below_narrow (s := 0.25*log C.R) (by linarith [h.r_d hd, hd.trillion]))
  have hp : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) hp.ne', log_exp]
  linarith [(h.log_p hd).2, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), h.r_large hd]

theorem Placed.outer_factor {z : ℂ} (hz : ‖z‖ ≤ 5 * C.R) :
    ‖C.right.val z - 1‖ ≤ narrow/500 := by
  have hr := zero_lt_one.trans h.one
  have hn := norm_pos_iff.mpr h.nz.2
  have hm : (C.m:ℝ) ≤ C.R := by linarith [C.m_bounds.2, h.p_le]
  have hb : C.m * ‖z / C.X‖ ≤ exp (-log C.R) := by
    rw [norm_div, ← mul_div_assoc]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hm hz (norm_nonneg _) hr.le) hn.le)
    rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) hn.ne',
      log_mul hr.ne' (by positivity), log_mul (by norm_num) hr.ne']
    linarith [h.logX, h.r_large hd, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have hi := hb.trans (below_narrow (by linarith [h.r_d hd, hd.trillion]))
  exact (pow_error hi (by linarith [narrow_small])).trans (by linarith)

include hx

theorem Placed.off (i : Fin (x.d-1)) : ‖C.offsets x i‖ ≤ exp (-0.75*log C.R) := by
  have hr := zero_lt_one.trans h.one
  rw [offsets, norm_div]
  apply le_trans (div_le_div_of_nonneg_right (hx.old i) hr.le)
  rw [← log_le_iff_le_exp (by positivity), log_div (exp_pos _).ne' hr.ne', log_exp]
  linarith [hx.upper, h.r_big hd, h.r_large hd]

include ho

theorem Perturb.profile_estimate (hp : C.Perturb x g b) {v : ℂ} (hv : ‖v‖ ≤ 5) :
    ∃ e : ℂ, ‖e‖ ≤ narrow / 50 ∧ deriv (C.profile x g) v =
      (1+e) * (∏ i, (v - C.offsets x i)) * (1-v)^C.p := by
  have hr := zero_lt_one.trans h.one
  have hv' : ‖C.h * v‖ ≤ 5 * C.R := by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hv hr.le
  obtain ⟨e, _, he, eq⟩ := hp.err
  have hB := hv'.trans ((show 5 * C.R ≤ ‖C.X‖ by nlinarith [h.far hd, h.one]).trans ho.domain)
  have he' := ((he _ hB).trans (h.delta hd)).trans (below_narrow (s := 20 * C.p)
    (by linarith [h.p_big hd]) |>.trans' (by rw [neg_mul]))
  have hrot := (hp.inner h hx hd ho).rot.trans (below_narrow (by linarith [hx.L_ge, hd.trillion]))
  have hmul := near_one hrot (h.outer_factor hd hv') (by linarith [narrow_small])
  have hm := near_one hmul (show ‖1+e (C.h*v)-1‖ ≤ narrow/1000 by simpa using he')
    (by linarith [narrow_small])
  refine ⟨b * C.right.val (C.h*v) * (1+e (C.h*v)) - 1, hm.trans (by linarith [narrow_pos]), ?_⟩
  have hd' : 1 ≤ x.d := by exact_mod_cast hd.one
  have heq (i) : C.h*v - x.roots i = C.h * (v-C.offsets x i) := by
    rw [offsets, mul_sub, mul_div_cancel₀ _ h.nz.1]
  rw [C.profile_deriv x hp.entire, eq, h.derivative, div_eq_iff (h.basis_ne hd hx), add_sub_cancel]
  unfold Q' left Input.P' basis
  simp only [Factor.val, mul_div_cancel_left₀ _ h.nz.1, heq, Finset.prod_mul_distrib, Fin.prod_const]
  rw [← mul_pow_sub_one (by omega : x.d ≠ 0) C.h]; ring

theorem Perturb.critical_value (hp : C.Perturb x g b) : ‖g C.h / C.V₀ x - 1‖ ≤ narrow / 10 := by
  have hc := mass_compare (C.profile_diff x hp.entire) (by simp [profile, hp.zero])
    (exp_pos _).le (div_nonneg narrow_pos.le (by norm_num : (0:ℝ) ≤ 50)) (C.offsets x)
    (h.off hd hx) (p := C.p) (fun t ht => hp.profile_estimate h hd hx ho
      (by rw [Complex.norm_real, norm_of_nonneg ht.1]; linarith [ht.2]))
  have hu := (pow_exp (by positivity) le_rfl (x.d - 1 + C.p + 1) (b := exp (-0.75 * log C.R))).trans
    (exp_le_exp.mpr (h.offset_cost hd))
  have hn := narrow_pos
  have hs := narrow_small
  have hh := (abs_le.mp (abs_exp_sub_one_le (show |narrow/1000| ≤ 1 by
    rw [abs_of_pos (by positivity : 0 < narrow/1000)]; linarith))).2
  rw [abs_of_pos (by positivity : 0 < narrow/1000)] at hh
  have hb : (1+narrow/50)*(1+exp (-0.75*log C.R))^(x.d-1+C.p+1)-1 ≤ narrow/10 := by
    nlinarith
  have hm := h.mass_pos hd
  have hi := hc.trans (mul_le_mul_of_nonneg_right hb hm.le)
  rw [profile, mul_one] at hi
  rw [Trial.V₀, ← div_div, div_sub_one (Complex.ofReal_ne_zero.mpr hm.ne'), norm_div,
    Complex.norm_real, norm_of_nonneg hm.le, div_le_iff₀ hm]
  exact hi

end Trial
end Baker

#print axioms Baker.Trial.Perturb.critical_value
