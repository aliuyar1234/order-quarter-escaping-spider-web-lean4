module

public import Audit.Neck

/-! The phase at k, and the small perturbed inverse that enters the
ramified sheet. The target is measured from the monomial model. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)

include hd in
theorem Input.k_lower : (x.d:ℝ)^2 ≤ (x.d:ℝ)^x.k := by
  apply pow_le_pow_right₀ hd.one
  by_contra! hh
  have hu : (x.k:ℝ) < 2 := by exact_mod_cast hh
  linarith [Input.Legal.k_range x hd, hd.logLo,
    mul_lt_mul_of_pos_right hu (by linarith [hd.logLo] : 0 < log x.d),
    hd.logSpread (by norm_num : (10:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 0.90)]

include hd hx

theorem Input.Legal.u_k : 10*x.L ≤ x.u x.k := by
  have hl : 100 ≤ (x.d:ℝ)^x.k := by
    linarith [Input.k_lower hd, hd.big, le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0)]
  have h₀ := (hx.u_bounds hd x.k).1
  unfold Input.base at h₀
  linarith [mul_le_mul_of_nonneg_right hl hx.L_pos.le, hx.L_pos]

namespace Family

variable (F : Family x) (s : I)

theorem start_phase : ∃ Z : ℂ, (F.trial s).h * Complex.exp Z = x.model (F.trial s).t x.k ∧
    Z.re = x.u x.k - log (F.trial s).R ∧ x.d * |Z.im| ≤ 0.31 := by
  let t := (F.trial s).t
  let ψ := x.ψ F.r (x.β s)
  have ht := (F.placed hx hd s).turn
  have ht' : (x.d:ℝ)*|t| ≤ 0.001 := by
    have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x.d)
    apply hh.trans
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hd.one) _)]
    nlinarith [Input.k_lower hd, hd.big]
  have hS (q) : x.S q ≤ (x.d:ℝ)^q := by
    induction q with
    | zero => simp [Input.S]
    | succ q ih =>
      rw [x.S_next, pow_succ]; nlinarith [one_le_pow₀ hd.one (n := q), hd.big]
  have hp : 0 < (x.d:ℝ)^x.q := zero_lt_one.trans_le (one_le_pow₀ hd.one)
  have hψ : (x.d:ℝ)*|ψ| ≤ 0.001*(x.d:ℝ)^x.q := by
    by_cases hq : x.q = 0
    · have he := F.active.resolve_right (by omega)
      simp [ψ, Input.ψ, he, Input.φ, hq]; norm_num
    have hh := Input.ψ_small hx F.r (x.β_bound s)
    rw [le_div_iff₀ (zero_lt_one.trans_le hd.one)] at hh
    change (x.d:ℝ)*|x.ψ _ _| ≤ _
    linarith [hd.big, le_self_pow₀ hd.one hq]
  have ha : x.d*|x.angle t ψ x.q| ≤ 0.002 := by
    rw [Input.angle, abs_div, abs_of_pos hp, ← mul_div_assoc, div_le_iff₀ hp]
    have hh := abs_sub_le ψ 0 (x.S x.q*t)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (x.geom _)] at hh
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) x.d),
      mul_le_mul_of_nonneg_left ht' (x.geom x.q), hS x.q]
  let a := x.angle t ψ x.q - x.β s
  refine ⟨((x.u x.k-F.r:ℝ):ℂ) + a*Complex.I, ?_, by simp [F.logR], ?_⟩
  · rw [Complex.exp_add, ← Complex.ofReal_exp]
    change -(F.v * exp F.r) * cis (x.β s) * (exp (x.u x.k-F.r) * cis a) =
      x.model (x.turn F.v ψ) x.k
    rw [Input.phase_k hx F.unit, show x.angle (x.turn F.v ψ) ψ x.q = x.β s + a by
        change x.angle t ψ x.q = _; unfold a; ring, cis_add,
      show exp (x.u x.k-F.r) = exp (x.u x.k) / exp F.r from exp_sub _ _, Complex.ofReal_div]
    have := Complex.ofReal_ne_zero.mpr (exp_pos F.r).ne'
    field_simp
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hh := abs_sub_le (x.angle t ψ x.q) 0 (x.β s)
  rw [sub_zero, zero_sub, abs_neg] at hh
  unfold a
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) x.d),
    (le_div_iff₀ (zero_lt_one.trans_le hd.one)).mp (x.β_bound s)]

theorem entry {g : ℂ → ℂ} {b e : ℂ} (hp : (F.trial s).Perturb x g b)
    (he : ‖e‖ ≤ epsilon x.d / 1000) :
    (F.trial s).Entry x g (x.model (F.trial s).t x.k * Complex.exp e) := by
  obtain ⟨Z, hz, hr, ha⟩ := F.start_phase hx hd s
  have h := F.placed hx hd s
  have h₀ : ‖e‖ ≤ 1/100 := by linarith [Input.Legal.eps_tube hd, Input.Legal.tube_small hd]
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm e).trans h₀)
  have h₂ : x.d * |(Z+e).im| ≤ 0.4 := by
    have hh : |e.im| ≤ tube x.d := by
      linarith [Complex.abs_im_le_norm e, Input.Legal.eps_tube hd, norm_nonneg e]
    rw [Complex.add_im]
    linarith [mul_le_mul_of_nonneg_left ((abs_add_le Z.im e.im).trans (add_le_add le_rfl hh))
      (Nat.cast_nonneg (α := ℝ) x.d), hd.tube_cost, narrow_small]
  refine ⟨?_, ?_, e, he, rfl⟩
  · rw [← hz, mul_assoc, ← Complex.exp_add]
    apply hp.neck h hd hx (F.output hx hd s) _ _ h₂ <;> rw [Complex.add_re, hr]
    · linarith [hx.u_k hd, hx.L_ge, hd.big]
    linarith [(F.scaled s).at_k hx hd F.active, h.r_large hd]
  have hi : |(Z+e).im| ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_right hd.one (abs_nonneg (Z+e).im)]
  rw [← hz, mul_assoc, ← Complex.exp_add, Trial.coord, mul_div_cancel_left₀ _ h.nz.1,
    Complex.log_exp (by linarith [(abs_le.mp hi).1, two_le_pi]) (by linarith [(abs_le.mp hi).2, two_le_pi])]
  exact hi

theorem enter {g : ℂ → ℂ} {b w : ℂ} (hp : (F.trial s).Perturb x g b)
    (hw : ‖w‖ ≤ epsilon x.d) : ∃ a, (F.trial s).Entry x g a ∧
      g a = x.model (F.trial s).t (x.k+1) * Complex.exp w := by
  let C := F.trial s
  have h := F.placed hx hd s
  have hi := hp.inner h hx hd (F.output hx hd s)
  let z := fun e => x.model C.t x.k * Complex.exp e
  let f := fun e => (w - C.localErr x g (z e)) / (x.d:ℂ)
  have hne (e) : z e ≠ 0 := mul_ne_zero (Input.model_ne hx _ _) (Complex.exp_ne_zero _)
  have hd' : 0 < (x.d:ℝ) := zero_lt_one.trans_le hd.one
  have hε := (Input.Legal.eps_tube hd).trans (Input.Legal.tube_small hd)
  have hbound (e) (he : ‖e‖ ≤ 1) : DifferentiableAt ℂ f e ∧ ‖f e‖ ≤ epsilon x.d/1000 ∧
      Complex.exp (C.localErr x g (z e)) = g (z e) / (C.rot*x.a*(z e)^x.d) := by
    have hs : log ‖z e‖ = x.u x.k + e.re := by
      unfold z; rw [norm_mul, Input.model_norm hx, Complex.norm_exp, ← exp_add, log_exp]
    have ha := abs_le.mp ((Complex.abs_re_le_norm e).trans he)
    have hl : x.L/2 ≤ log ‖z e‖ := by linarith [hx.u_k hd, hd.big, hx.L_ge]
    have hu : log ‖z e‖ ≤ 0.74*log C.R := by
      change _ ≤ 0.74*log (F.trial s).R
      linarith [(F.scaled s).at_k hx hd F.active, h.r_large hd]
    have hh := hi.local_chart h hx hd (hne e) hl hu
    have hh' := hi.monomial h hx hd ((le_log_iff_exp_le (norm_pos_iff.mpr (hne e))).mp hl)
      (by rw [rpow_def_of_pos (zero_lt_one.trans h.one), ← log_le_iff_le_exp (norm_pos_iff.mpr (hne e))];
          change log ‖z e‖ ≤ log C.R * 0.74; linarith)
    have hδ := hx.small_log hd (by norm_num : (0.1:ℝ) ≤ 0.35)
    have he' : ‖C.localErr x g (z e)‖ ≤ epsilon x.d :=
      (log_near_one hh' (by linarith)).2.trans (by linarith [exp_pos (-0.35*x.L)])
    have hz : DifferentiableAt ℂ z e := by unfold z; fun_prop
    refine ⟨((differentiableAt_const w).sub (hh.1.comp (g := C.localErr x g) (f := z) e hz)).div_const _,
      ?_, hh.2.2⟩
    unfold f; rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd']
    linarith [norm_sub_le w (C.localErr x g (z e)), norm_nonneg w,
      mul_le_mul_of_nonneg_left hd.big (show 0 ≤ epsilon x.d from (exp_pos _).le)]
  obtain ⟨p, _, hfix⟩ := small_fixed (T := Unit) (F := fun _ => f) (δ := epsilon x.d/1000)
    (by linarith) (fun _ _ => continuous_const) (fun _ e he => (hbound e he).1)
    (fun _ e he => (hbound e he).2.1)
  let e := p ()
  have he : ‖e‖ ≤ epsilon x.d / 1000 := (hfix ()).1
  refine ⟨z e, F.entry hx hd s hp he, ?_⟩
  have hd₀ : (x.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx.big; omega)
  have hfx : (w - C.localErr x g (z e)) / (x.d:ℂ) = e := (hfix ()).2.1
  have heq : w = C.localErr x g (z e) + (x.d:ℂ) * e := by
    linear_combination (div_eq_iff hd₀).mp hfx
  have hb := (hbound e (he.trans (by linarith))).2.2
  have hrot : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hrot hx.nz) (pow_ne_zero _ (hne e)))] at hb
  rw [← hb, heq, Complex.exp_add, Complex.exp_natCast_mul, Input.model]
  change _ = C.rot * x.a * x.model C.t x.k ^ x.d * _
  unfold z; rw [mul_pow]; ring

end Family
end Baker

#print axioms Baker.Family.enter
