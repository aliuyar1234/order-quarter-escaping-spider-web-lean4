module

public import Audit.Cross

/-! The phase accuracy at h must survive the subtraction of two very
close logarithms. Integrate the difference before estimating it. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Trial

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hd hx ho

theorem Placed.summit_floor : exp (-(C.p:ℝ)) ≤ ‖C.Q x C.h / C.basis x‖ := by
  have hm := h.mass_pos hd
  have hQ : C.Perturb x (C.Q x) 1 := h.fits 0 0
  have hu := (norm_near (hQ.critical_value h hd hx ho)).1
  rw [V₀, ← div_div, norm_div, Complex.norm_real, norm_of_nonneg hm.le, le_div_iff₀ hm] at hu
  have hl := exp_le_exp.mpr (h.log_mass hd).1
  rw [exp_log hm] at hl
  apply le_trans _ hu
  linarith [exp_margin (a := -(C.p:ℝ)) (b := -0.2501*x.d*log C.R) (by norm_num : (0:ℝ) < 2)
    (by linarith [h.x_room hd, h.p_big hd]), mul_le_mul_of_nonneg_right narrow_small hm.le]

private theorem radialBound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖deriv (C.profile x (C.Q x)) t‖ ≤ exp (2*C.p) := by
  have hQ : C.Perturb x (C.Q x) 1 := h.fits 0 0
  have ht' : ‖(t:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, norm_of_nonneg ht.1]; exact ht.2
  obtain ⟨e, he, eq⟩ := hQ.profile_estimate h hd hx ho (ht'.trans (by norm_num))
  have h1 : ‖1+e‖ ≤ 2 := (norm_add_le (1:ℂ) e).trans (by rw [norm_one]; linarith [narrow_small])
  have h2 := (prod_bound _ (t:ℂ) (h.off hd hx)).trans (pow_exp (b := 1) (by positivity)
    (by linarith [exp_le_one_iff.mpr (show -0.75*log C.R ≤ 0 by linarith [h.r_large hd])]) _)
  have h3 : ‖1-(t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  rw [eq, norm_mul, norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h3)).trans ?_
  apply (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans
  have hu : ((x.d-1:ℕ):ℝ) ≤ x.d := Nat.cast_le.mpr (Nat.sub_le _ _)
  exact exp_margin (by norm_num) (by linarith [h.d_p hd, hd.one])

include hp

private theorem difference : ‖g C.h / C.basis x - b * (C.Q x C.h / C.basis x)‖ ≤ exp (-10*C.p) := by
  let P := C.profile x (C.Q x)
  let F := C.profile x g
  let A := fun t => F t - b * P t
  have hP : Differentiable ℂ P := C.profile_diff x (C.polynomial x).1
  have hF : Differentiable ℂ F := C.profile_diff x hp.entire
  have hdA (t) : HasDerivAt A (deriv F t - b * deriv P t) t :=
    (hF t).hasDerivAt.sub ((hP t).hasDerivAt.const_mul b)
  obtain ⟨e, _, he, eq⟩ := hp.err
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv A t‖ ≤ exp (-10 * C.p) := by
    have hw : ‖C.h * (t:ℂ)‖ ≤ (C.out x 0 0).B := by
      rw [norm_mul, Complex.norm_real, norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans (h.distant.trans ho.domain)
    have heq : deriv F t = b * deriv P t * (1 + e (C.h*t)) := by
      rw [show F = _ from rfl, show P = _ from rfl, C.profile_deriv x hp.entire,
        C.profile_deriv x (C.polynomial x).1, eq, (C.polynomial x).2.2, h.derivative]; ring
    rw [(hdA t).deriv, heq, mul_one_add, add_sub_cancel_left, norm_mul, norm_mul, hp.unit, one_mul]
    exact (mul_le_mul (radialBound h hd hx ho ht) ((he _ hw).trans (h.delta hd)) (norm_nonneg _) (exp_pos _).le).trans
      (by rw [← exp_add, exp_le_exp]; linarith [h.p_big hd])
  have hh := Baker.along (fun t => (hdA t).differentiableAt) zero_le_one ha
  simpa [A, P, F, profile, hp.zero, (C.polynomial x).2.1] using hh

theorem Perturb.drift : ‖C.rise x g - C.rise x (C.Q x)‖ ≤ 4*(C.out x 0 0).σ := by
  have hQ : C.Perturb x (C.Q x) 1 := h.fits 0 0
  have hr {G : ℂ → ℂ} {a} (hh : C.Perturb x G a) : Residue (G C.h / C.basis x) := by
    have hi := (hh.summit h hd hx ho).1
    exact ⟨slit_of_angle (div_ne_zero (hh.critical_log h hd hx ho).1 (h.basis_ne hd hx))
      (hi.trans (by norm_num)), hi.trans (by norm_num)⟩
  have hn := div_ne_zero (hQ.critical_log h hd hx ho).1 (h.basis_ne hd hx)
  rw [Trial.rise, Trial.rise, sub_sub_sub_cancel_right,
    show (4:ℝ)*(C.out x 0 0).σ = 2*(2*(C.out x 0 0).σ) by ring]
  refine (hr hp).compare (hr hQ) ?_ (by linarith [sigma_small (C := C) hd])
  apply (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
  rw [div_sub' hn, mul_comm _ b, norm_div]
  suffices exp (-10*(C.p:ℝ)) ≤ (C.out x 0 0).σ * ‖C.Q x C.h / C.basis x‖ by
    linarith [(div_le_iff₀ (norm_pos_iff.mpr hn)).mpr ((difference h hd hx ho hp).trans this), hp.rot]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.summit_floor hd hx ho) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  change _ ≤ -((C.D x:ℝ)^(0.88:ℝ)) + _
  linarith [rpow_le_self_of_one_le (hd.one.trans (Nat.cast_le.mpr (C.increases x)))
    (by norm_num : (0.88:ℝ) ≤ 1), (h.degree_bounds hd).2, h.p_big hd]

end Baker.Trial
