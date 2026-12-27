module

public import Audit.Tube

/-! Every allowed perturbation hits the same relative disk about `aim`
throughout the model tube, uniformly in the trial value of X. -/

@[expose] public section

open Real Set

namespace Baker

private theorem combine {P A B e : ℂ} {d t : ℝ} (hd : 1 ≤ d) (ht : t ≤ 1)
    (hp : ‖P‖ ≤ 2) (hp' : ‖P-1‖ ≤ 2*(narrow/1000)+2*d*(1-t))
    (ha : ‖A-1‖ ≤ narrow/100 + 2*(1-t)) (hb : ‖B-1‖ ≤ 2*(narrow/1000))
    (he : ‖e‖ ≤ narrow/50) : ‖P*A*(B*(1+e))-1‖ ≤ narrow/10 + 20*d*(1-t) := by
  have h1 : ‖P*A-1‖ ≤ 2*‖A-1‖ + ‖P-1‖ := by
    rw [show P*A-1 = P*(A-1)+(P-1) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have h2 := near_one hb (show ‖1+e-1‖ ≤ narrow/50 by simpa using he) (by linarith [narrow_small])
  exact (near_one h1 h2 (by linarith [narrow_small])).trans (by
    linarith [narrow_pos, mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr ht)])

namespace Input

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)

include hx hd

theorem Legal.radial_shape {z : ℂ} {t : ℝ} (hz : exp (x.L/2) ≤ ‖z‖) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖∏ i, ((t:ℂ)-x.roots i/z)‖ ≤ 2 ∧
      ‖(∏ i, ((t:ℂ)-x.roots i/z))-1‖ ≤ 2*(narrow/1000)+2*x.d*(1-t) := by
  have hr (i) : ‖x.roots i / z‖ ≤ exp (-0.4*x.L) := by
    rw [norm_div]
    apply (div_le_div₀ (exp_pos (x.L/10)).le (hx.old i) (exp_pos _) hz).trans
    rw [← exp_sub, exp_le_exp]; linarith
  have h1 : (↑(x.d-1:ℕ):ℝ) ≤ x.d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have h2 : exp (-0.4*x.L) ≤ tube x.d := by
    have hh := hd.spread (by norm_num : (10:ℝ) ≤ 1000000) (by norm_num : (0.94:ℝ)+0.01 ≤ 1)
    rw [rpow_one] at hh
    apply exp_le_exp.mpr; linarith [hx.L_ge, hd.one]
  have hm := (mul_le_mul h1 h2 (exp_pos _).le (by positivity)).trans hd.tube_cost
  have hh := shape (fun i => x.roots i/z) hr (exp_pos _).le hm (by linarith [narrow_small]) ht
  exact ⟨hh.1, hh.2.trans (by gcongr; exact sub_nonneg.mpr ht.2)⟩

variable {r β : ℝ} {z v X b : ℂ} {g : ℂ → ℂ} (hs : x.Scale r) (hk : x.active)
  (hv : ‖v‖ = 1) (ha : x.a * v ^ x.d = v * ‖x.a‖) (hβ : |β| ≤ 0.3/x.d)
  (hX : ‖X / x.aim r v β - 1‖ ≤ 1/10) (hp : (x.trial r v β X).Perturb x g b)

include hs hk hv ha hβ hX hp

theorem impact (hz : ‖z / x.model (x.trial r v β X).t x.n - 1‖ ≤ tube x.d) :
    ‖g z / x.aim r v β - 1‖ ≤ narrow/3 := by
  let C := x.trial r v β X
  obtain ⟨h, hs', ho⟩ := hs.offer hx hd hk hv hβ hX
  rcases lt_or_ge 1.22 x.E with he | he
  · rw [aim, twist, boost, ite_eq_left he, ite_eq_left he, cis_zero, Complex.ofReal_one, mul_one, mul_one]
    exact Trial.Perturb.first_hit h hx hd hs' ho hp he hz
  have hq := hk.resolve_left (not_lt.mpr he)
  have hc := hs.W_cost hx hd he hq
  have hw : 100001000 ≤ x.W r := by
    linarith [(hs.W_range hx hd he hq).1, hs.room_d hx hd, hd.trillion,
      mul_le_mul_of_nonneg_right hd.one ((exp_pos _).trans_le (hs.lower hx hd)).le]
  obtain ⟨hl, hu, _⟩ := Trial.tube_bounds h hx hd hs' hz
  have hn := norm_pos_iff.mp ((exp_pos _).trans_le hl)
  let F := fun t : ℂ => g (z*t) / x.aim r v β
  have hg := hp.entire
  have hf : Differentiable ℂ F := by unfold F; fun_prop
  rw [show g z / x.aim r v β = F 1 by simp [F]]
  apply middle_endpoint hf (by simp [F, hp.zero]) hw hc.2.1
  intro t ht
  obtain ⟨e, he', eq⟩ := Trial.radial h hx hd ho hp hn hu ht
  have hA := hs.factor_gain hx hd he hq hv ha hβ hz ht
  obtain ⟨hP, hP'⟩ := hx.radial_shape hd hl ht
  have hB := pow_error (z := 1-z / x.model C.t x.n) (n := x.d) (a := narrow/1000)
    (by rw [norm_sub_rev]; exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans hd.tube_cost)
    (by linarith [narrow_small])
  rw [sub_sub_cancel] at hB
  refine ⟨_, combine hd.one ht.2 hP hP' hA hB he', ?_⟩
  have hder : deriv F t = deriv g (z*t)*z / x.aim r v β := by
    have hh := (((hg (z*t)).hasDerivAt.comp (t:ℂ) ((hasDerivAt_id' _).const_mul z)).div_const
      (x.aim r v β)).deriv
    rw [mul_one] at hh; exact hh
  have hrot : C.rot ≠ 0 := Complex.exp_ne_zero _
  have hd' : (x.d:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hd.one).ne'
  have hw' := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hc.1).ne'
  have he1 := Complex.ofReal_ne_zero.mpr (exp_pos (x.W r)).ne'
  have he2 := Complex.ofReal_ne_zero.mpr (exp_pos (x.W r*t)).ne'
  have hh := model_ne hx C.t x.n
  have hb : x.aim r v β = C.rot*x.a*x.model C.t x.n^x.d * cis (x.twist r β) *
      (x.d / (x.W r:ℂ) * exp (x.W r)) := by
    rw [aim, boost, ite_eq_right (not_lt.mpr he), model, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast]; rfl
  rw [hder, eq, hb, mul_sub (x.W r), mul_one, exp_sub, Complex.ofReal_mul, Complex.ofReal_div,
    div_pow]
  change C.rot * x.d * x.a * _ * _ * _ * _ / _ = _
  have hn' := hx.nz
  field_simp

end Input
end Baker

#print axioms Baker.Input.impact
