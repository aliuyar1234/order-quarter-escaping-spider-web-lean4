module

public import Audit.Aim

/-! Quantitative endpoint integration. We compare complex primitives by
majorizing the difference of their derivatives, with an exponential
envelope on the real segment. This does not require positivity of the
integrand or a choice of argument of its integral. -/

@[expose] public section

open Real Set

namespace Baker

theorem envelope {F : ℝ → ℂ} {f : ℝ → ℂ} {a b L C : ℝ} (hab : a ≤ b) (hl : 0 < L)
    (hc : 0 ≤ C) (hd : ∀ t, HasDerivAt F (f t) t)
    (hb : ∀ t ∈ Ico a b, ‖f t‖ ≤ C * exp (L * (t-b))) : ‖F b‖ ≤ ‖F a‖ + C/L := by
  let B := fun t => ‖F a‖ + C/L * exp (L * (t-b))
  have hB (t) : HasDerivAt B (C * exp (L*(t-b))) t := by
    have h := (((((hasDerivAt_id' t).sub_const b).const_mul L).exp).const_mul (C/L)).const_add ‖F a‖
    convert h using 1
    field_simp
  have h0 : ‖F a‖ ≤ B a := le_add_of_nonneg_right (by positivity)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) h0 hB hb (right_mem_Icc.mpr hab)
  simpa [B] using h

theorem middle_endpoint {F : ℂ → ℂ} (hf : Differentiable ℂ F) (h0 : F 0 = 0)
    {W d : ℝ} (hw : 100001000 ≤ W) (hc : d / W ≤ narrow / 10000)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∃ u : ℂ,
      ‖u - 1‖ ≤ narrow/10 + 20*d*(1-t) ∧ deriv F t = u * ↑(exp (W*(t-1))*W)) :
    ‖F 1 - 1‖ ≤ narrow/3 := by
  have hp : 0 < W := by linarith
  have hn := narrow_pos
  let A := fun t : ℝ => F t - ↑(exp (W*(t-1)))
  have hA (t : ℝ) : HasDerivAt A (deriv F t - ↑(exp (W*(t-1))*W)) t := by
    have he := (((hasDerivAt_id' t).sub_const 1).const_mul W).exp
    rw [mul_one] at he
    exact (hf t).hasDerivAt.comp_ofReal.sub he.ofReal_comp
  have h := envelope zero_le_one (half_pos hp)
    (show 0 ≤ narrow/8*W by positivity) hA
  have hb' : ‖A 1‖ ≤ ‖A 0‖ + narrow/8*W/(W/2) := by
    apply h
    intro t ht
    obtain ⟨u, hu, he⟩ := hb t ⟨ht.1, ht.2.le⟩
    rw [he, ← sub_one_mul, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
    let s := W/2*(1-t)
    have hs : 0 ≤ s := mul_nonneg (half_pos hp).le (sub_nonneg.mpr ht.2.le)
    have hi : ‖u-1‖ ≤ narrow/8*exp s := by
      have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hc) (sub_nonneg.mpr ht.2.le)
      have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp s) hn.le
      have h3 := mul_nonneg hn.le hs
      unfold s at *
      linarith
    apply le_trans (mul_le_mul_of_nonneg_right hi (by positivity))
    rw [← mul_assoc, mul_assoc (narrow/8), ← exp_add, show s+W*(t-1) = W/2*(t-1) by unfold s; ring]
    exact le_of_eq (by ring)
  rw [show narrow/8*W/(W/2) = narrow/4 by field_simp; ring] at hb'
  simp only [A, Complex.ofReal_one, Complex.ofReal_zero, h0, sub_self, mul_zero, exp_zero,
    zero_sub, mul_neg, mul_one, norm_neg, Complex.norm_real, norm_of_nonneg (exp_pos _).le] at hb'
  linarith [below_narrow hw]

theorem log_quadratic {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖Complex.log (1+z) - z‖ ≤ ‖z‖^2 := by
  apply le_trans (Complex.norm_log_one_add_sub_self_le (by linarith : ‖z‖ < 1))
  have h := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (show 1/2 ≤ 1-‖z‖ by linarith)
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)]

theorem cis_linear {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖cis θ - 1‖ ≤ 2*|θ| ∧ ‖cis θ - 1 - θ*Complex.I‖ ≤ θ^2 := by
  have hn : ‖(θ:ℂ)*Complex.I‖ = |θ| := by simp
  have hh := hn.le.trans hθ
  exact ⟨(Complex.norm_exp_sub_one_le hh).trans_eq (by rw [hn]),
    (Complex.norm_exp_sub_one_sub_id_le hh).trans_eq (by rw [hn, sq_abs])⟩

theorem power_gain {z : ℂ} {p : ℕ} {W θ t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hw : 1 ≤ W)
    (hθ : W*|θ| ≤ 1) (hs : W*θ^2 ≤ narrow/1000) (hz : ‖z‖ ≤ 1/2)
    (hp : p*‖z‖^2 ≤ narrow/1000) (he : ‖(p:ℂ)*z - ↑(W*t)*cis θ‖ ≤ narrow/1000) :
    ‖(1+z)^p / (exp (W*t) * cis (W*θ)) - 1‖ ≤ narrow/100 + 2*(1-t) := by
  have hw' := zero_lt_one.trans_le hw
  have ht' := ht.1
  have ha := (cis_linear ((le_mul_of_one_le_left (abs_nonneg θ) hw).trans hθ)).2
  let e := (p:ℂ)*Complex.log (1+z) - (W*t:ℝ) - ↑(W*t*θ)*Complex.I
  have hb : ‖e‖ ≤ 3*narrow/1000 := by
    have h1 := mul_le_mul_of_nonneg_left (log_quadratic hz) (Nat.cast_nonneg (α := ℝ) p)
    have h2 := mul_le_mul_of_nonneg_left ha (mul_nonneg hw'.le ht')
    have h3 := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hw'.le (sq_nonneg θ))
    rw [show e = (p:ℂ)*(Complex.log (1+z)-z) + (↑p*z-↑(W*t)*cis θ) +
      ↑(W*t)*(cis θ-1-θ*Complex.I) by unfold e; push_cast; ring]
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
    linarith
  have h1 : 1+z ≠ 0 := by intro h; rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hz; linarith
  have heq : (1+z)^p / (exp (W*t) * cis (W*θ)) = Complex.exp e * cis (W*θ*(t-1)) := by
    unfold cis
    rw [div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne') (Complex.exp_ne_zero _)),
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      show e + ↑(W*θ*(t-1))*Complex.I + (↑(W*t)+↑(W*θ)*Complex.I) =
        p*Complex.log (1+z) by unfold e; push_cast; ring, Complex.exp_natCast_mul, Complex.exp_log h1]
  have ht1 : |W*θ*(t-1)| ≤ 1-t := by
    rw [abs_mul, abs_mul, abs_of_pos hw', abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr ht.2)]
  rw [heq, show Complex.exp e * cis (W*θ*(t-1))-1 = (Complex.exp e-1)*cis (W*θ*(t-1)) +
    (cis (W*θ*(t-1))-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, cis_norm, mul_one]
  linarith [Complex.norm_exp_sub_one_le (hb.trans (by linarith [narrow_small])),
    (cis_linear (ht1.trans (by linarith))).1, narrow_pos]

end Baker
