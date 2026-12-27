module

public import Audit.Boost

/-! Derivative on the segment to any point of the model tube. The old
roots are controlled absolutely near t = 0. -/

@[expose] public section

open Real Set

namespace Baker

theorem shape {l : ℕ} {δ ε t : ℝ} (a : Fin l → ℂ) (ha : ∀ i, ‖a i‖ ≤ δ)
    (hd : 0 ≤ δ) (hm : l*δ ≤ ε) (he : ε ≤ 1/2) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖∏ i, ((t:ℂ) - a i)‖ ≤ 2 ∧ ‖(∏ i, ((t:ℂ) - a i)) - 1‖ ≤ 2*ε+2*l*(1-t) := by
  have hp := ht.1
  have h1 := prod_bound a (t:ℂ) ha
  have h2 := prod_error (z := (t:ℂ)) a hd ha
  rw [Complex.norm_real, norm_of_nonneg hp] at h1 h2
  have h3 : (t+δ)^l ≤ 1+2*ε := by
    apply (pow_exp (by positivity) (add_le_add ht.2 le_rfl) l).trans
    have hh := (abs_le.mp (abs_exp_sub_one_le (show |ε| ≤ 1 by
      rw [abs_of_nonneg (le_trans (by positivity) hm)]; linarith))).2
    rw [abs_of_nonneg (le_trans (by positivity) hm)] at hh
    linarith [exp_le_exp.mpr hm]
  refine ⟨by linarith, (norm_sub_le_norm_sub_add_norm_sub _ ((t:ℂ)^l) _).trans ?_⟩
  have h4 := one_add_mul_le_pow (show -2 ≤ t-1 by linarith) l
  rw [add_sub_cancel] at h4
  have h5 : t^l ≤ 1 := pow_le_one₀ hp ht.2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h5)]
  rw [← Complex.ofReal_pow] at h2
  linarith

namespace Trial

variable {x : Input} {C : Trial} {N : ℕ} {z b : ℂ} {t : ℝ} {g : ℂ → ℂ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d) (hs : x.Scale (log C.R))
  (ho : C.Output x) (hp : C.Perturb x g b)

include h hd hx hs

theorem tube_bounds (hz : ‖z / x.model C.t x.n - 1‖ ≤ tube x.d) :
    exp (x.L/2) ≤ ‖z‖ ∧ ‖z‖ ≤ C.R ∧ (1.22 < x.E → ‖z‖ ≤ C.R ^ (0.74:ℝ)) := by
  obtain ⟨hn, hl⟩ := Input.tube_log hx hd hz
  have hr := h.r_large hd
  have hu := (abs_le.mp hl).2
  have hz' := norm_pos_iff.mpr hn
  refine ⟨(le_log_iff_exp_le hz').mp ?_, (log_le_log_iff hz' (zero_lt_one.trans h.one)).mp ?_,
    fun he => ?_⟩
  · linarith [hx.u_ge x.n, hx.L_ge, hd.big, (abs_le.mp hl).1]
  · linarith [(hs.base_bounds hx hd).2.1]
  rw [rpow_def_of_pos (zero_lt_one.trans h.one), ← log_le_iff_le_exp hz']
  linarith [(hs.first_window hx hd he).1]

omit hs in
theorem radial (ho : C.Output x) (hp : C.Perturb x g b) (hn : z ≠ 0) (hz : ‖z‖ ≤ C.R)
    (ht : t ∈ Icc (0:ℝ) 1) : ∃ e : ℂ, ‖e‖ ≤ narrow/50 ∧ deriv g (z*t)*z =
      C.rot * x.d * x.a * z^x.d * (1+e) * (∏ i, ((t:ℂ)-x.roots i/z)) * C.left.val (z*t) := by
  have hr := zero_lt_one.trans h.one
  have ht' : ‖z*t/C.h‖ ≤ 5 := by
    rw [norm_div, norm_mul, Complex.norm_real, norm_of_nonneg ht.1, div_le_iff₀ (norm_pos_iff.mpr h.nz.1)]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans (by change _ ≤ 5*C.R; linarith)
  obtain ⟨e, he, heq⟩ := hp.profile_estimate h hd hx ho ht'
  refine ⟨e, he, ?_⟩
  have hf (i) : z*t/C.h - C.offsets x i = (z/C.h)*((t:ℂ)-x.roots i/z) := by
    unfold offsets; field_simp
  rw [profile_deriv C x hp.entire, mul_div_cancel₀ _ h.nz.1, div_eq_iff (h.basis_ne hd hx)] at heq
  simp_rw [hf, Finset.prod_mul_distrib, Fin.prod_const] at heq
  rw [← mul_pow_sub_one (by have := hx.big; omega : x.d ≠ 0) z]
  unfold basis at heq
  rw [← mul_pow_sub_one (by have := hx.big; omega : x.d ≠ 0) C.h, div_pow] at heq
  rw [← eq_div_iff h.nz.1] at heq
  rw [heq, left, Factor.val]
  have ht0 := h.nz.1
  field_simp

include hp ho

theorem Perturb.first_hit (he : 1.22 < x.E) (hz : ‖z / x.model C.t x.n - 1‖ ≤ tube x.d) :
    ‖g z / x.model C.t (x.n+1) - 1‖ ≤ narrow/3 := by
  obtain ⟨hl, _, hu⟩ := tube_bounds h hx hd hs hz
  have hm := (hp.inner h hx hd ho).monomial h hx hd hl (hu he)
  have hm' : exp (-0.35*x.L) ≤ narrow/1000 := by
    rw [neg_mul]; exact below_narrow (by linarith [hx.L_ge, hd.trillion])
  have hh := pow_error (z := 1-z / x.model C.t x.n) (n := x.d) (a := narrow/1000)
    (by rw [norm_sub_rev]; exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans hd.tube_cost)
    (by linarith [narrow_small])
  rw [sub_sub_cancel] at hh
  have hs' := near_one (hm.trans hm') hh (by linarith [narrow_small])
  have hn := norm_pos_iff.mp ((exp_pos _).trans_le hl)
  have hr : C.rot ≠ 0 := Complex.exp_ne_zero _
  have ha := hx.nz
  rw [Input.model, show cis C.t = C.rot from rfl,
    show g z / (C.rot*x.a*x.model C.t x.n^x.d) = g z / (C.rot*x.a*z^x.d) *
      (z/x.model C.t x.n)^x.d by rw [div_pow]; field_simp]
  exact hs'.trans (by linarith [narrow_pos])

end Trial
end Baker
