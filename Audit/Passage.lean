module

public import Audit.Reentry

/-! Section 6 to Section 7. The incoming path need only run up to its
first crossing of the critical level. We do not require a lift through
the branch value, or any radial monotonicity along the path. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

theorem Input.Scale.at_k {x : Input} {r : ℝ} {N : ℕ} (hs : x.Scale r)
    (hx : x.Legal N) (hd : Large x.d) (hk : x.active) : x.u x.k ≤ 0.739*r := by
  by_cases hq : x.q = 0
  · have hh := (hs.first_window hx hd (hk.resolve_right (by omega))).1
    simpa [Input.n, hq] using hh
  have h₁ : x.k < x.n := by unfold Input.n; omega
  linarith [hs.before hx hd h₁, (exp_pos _).trans_le (hs.lower hx hd)]

namespace Trial

structure Entry (C : Trial) (x : Input) (g : ℂ → ℂ) (a : ℂ) : Prop where
  inside : a ∈ C.branch x g
  angle : |(C.coord a).im| ≤ 1/2
  start : ∃ e : ℂ, ‖e‖ ≤ epsilon x.d / 1000 ∧ x.model C.t x.k * Complex.exp e = a

structure Incoming (C : Trial) (x : Input) (g : ℂ → ℂ) (H : Set ℂ) (a : ℂ) (W : I → ℂ) : Prop where
  cont : Continuous W
  start : W 0 = C.level g a
  inside : ∀ t, W t ∈ x.box (g C.h) ∧ Complex.exp (W t) * g C.h ∈ H
  below : ∀ t < 1, (W t).re < 0
  finish : (W 1).re = 0
  cone : ∀ t, |(W t - W 0).im| ≤ (W t - W 0).re

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b a : ℂ} {N : ℕ} {W : I → ℂ} {H : Set ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include hd in
theorem tolerance_small : tolerance (C.D x) ≤ 1/3 := by
  have hi : (x.d:ℝ) ≤ C.D x := Nat.cast_le.mpr (C.increases x)
  apply le_trans _ (by norm_num : (1:ℝ)/100 ≤ 1/3)
  apply small_exp
  linarith [hd.gap, rpow_le_rpow_of_exponent_le hd.one (by norm_num : (0.01:ℝ) ≤ 0.79),
    rpow_le_rpow (by positivity) hi (by norm_num : (0:ℝ) ≤ 0.79)]

include h hd hx ho hp

private theorem from_entry (ha : a ∈ C.branch x g) (hl : ‖a‖ < C.reach)
    (hH : g ⁻¹' H ⊆ H) (hw : C.Incoming x g H a W)
    (he : ‖Complex.exp (W 1) - 1‖ ≤ tolerance (C.D x)) :
    ∃ (μ : I → ℂ) (u : I), u < 1 ∧ Continuous μ ∧ μ 0 = a ∧ ‖μ 1‖ = C.reach ∧
      ∀ t, μ t ∈ C.branch x g ∩ H ∧ C.level g (μ t) = W (t * u) := by
  have hv := (hp.critical_log h hd hx ho).1
  let γ := fun t => Complex.exp (W t) * g C.h
  have hc : Continuous γ := hw.cont.cexp.mul continuous_const
  have hγ (t) : Complex.log (γ t / g C.h) = W t := Input.box_log hv (hw.inside t).1
  have h₀ : γ 0 = g a := by
    unfold γ
    rw [hw.start, level, Complex.exp_log
      (div_ne_zero (hp.branch_info h hd hx ho ha).2.2.1 hv), div_mul_cancel₀ _ hv]
  have stay (t) : γ t ∈ x.sector (g C.h) ∩ H := ⟨mem_image_of_mem _ (hw.inside t).1, (hw.inside t).2⟩
  have miss (t) (ht : t < 1) : γ t ≠ g C.h := by
    intro eq
    have hh := hw.below t ht
    rw [← hγ, eq, div_self hv, Complex.log_one, Complex.zero_re] at hh
    exact lt_irrefl _ hh
  have close : ‖γ 1 / g C.h - 1‖ ≤ tolerance (C.D x) := by
    rw [show γ 1 = _ from rfl, mul_div_cancel_right₀ _ hv]; exact he
  have hr : 0 < C.R-C.reach := by linarith [h.reach_small hd, h.one]
  obtain ⟨μ, u, hu, hm, h₁, h₂, hμ⟩ := (hp.sheet h hd hx ho).lift (exp_pos _)
    (tolerance_small hd) hr (fun _ _ hz => hp.inner_circle h hd hx ho hz) ha hl
    (by change C.reach ≤ C.R - _; linarith) hH hc h₀ stay miss close
  exact ⟨μ, u, hu, hm, h₁, h₂, fun t => ⟨(hμ t).1, by rw [level, (hμ t).2, hγ]⟩⟩

theorem Perturb.passage (hs : x.Scale (log C.R)) (hk : x.active) (hH : g ⁻¹' H ⊆ H)
    (hslt : C.clear x g) (ha : C.Entry x g a) (hw : C.Incoming x g H a W)
    (he : ‖Complex.exp (W 1) - 1‖ ≤ tolerance (C.D x)) : C.Route x H := by
  obtain ⟨e, hε, heq⟩ := ha.start
  have h₀ : ‖e‖ ≤ 1/100 := by
    linarith [Input.Legal.eps_tube hd, Input.Legal.tube_small hd, norm_nonneg e]
  have hh := abs_le.mp ((Complex.abs_re_le_norm e).trans h₀)
  have ha' : log ‖a‖ = x.u x.k + e.re := by
    rw [← heq, norm_mul, Input.model_norm hx, Complex.norm_exp, ← exp_add, log_exp]
  have hr := h.r_large hd
  have hlo : log ‖a‖ ≤ 0.7391*log C.R := by linarith [hs.at_k hx hd hk]
  have hn := (hp.branch_info h hd hx ho ha.inside).1
  have hl : ‖a‖ < C.reach := (log_lt_iff_lt_exp (norm_pos_iff.mpr hn)).mp (by linarith)
  obtain ⟨μ, u, hu, hc, hstart, hend, hμ⟩ := from_entry h hd hx ho hp ha.inside hl hH hw he
  have hm (t) := (hμ t).1.1
  have hne (t) := (hp.branch_info h hd hx ho (hm t)).1
  have below (t) : (C.level g (μ t)).re < 0 := by
    rw [(hμ t).2]; exact hw.below _ (unitInterval.mul_le_right.trans_lt hu)
  let V := fun t => C.coord (μ t) - C.coord a + e
  have hV (t) : x.u x.k + (V t).re = log ‖μ t‖ := by
    rw [show V t = _ from rfl, Complex.add_re, Complex.sub_re, h.coord_re (hne t), h.coord_re hn]
    linarith
  have hν : x.ν = 0.94 := ite_eq_right (by rintro ⟨hle, hq⟩; exact (hk.resolve_right (by omega)).not_ge hle)
  have h0 : V 0 = e := by simp [V, hstart]
  have hc' : Continuous (fun t => C.coord (μ t)) := (hc.div_const _).clog fun t => hslt _ (hm t)
  refine ⟨V, (hc'.sub continuous_const).add continuous_const, h0.symm ▸ hε,
    by rw [hν, hV, hend, reach, log_exp], fun t => ?_⟩
  have hang : |(C.coord (μ t) - C.coord a).im| ≤ 4.5 := by
    have ha₁ : |(C.coord (μ t)).im| ≤ π := by rw [coord, Complex.log_im]; exact Complex.abs_arg_le_pi _
    rw [Complex.sub_im]
    have hv := abs_sub_le (C.coord (μ t)).im 0 (C.coord a).im
    rw [sub_zero, zero_sub, abs_neg] at hv; linarith [ha.angle, pi_le_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show V t = _ from rfl, Complex.exp_add, mul_comm _ (Complex.exp e), ← mul_assoc, heq,
      Complex.exp_sub, coord, coord, Complex.exp_log (div_ne_zero (hne t) h.nz.1),
      Complex.exp_log (div_ne_zero hn h.nz.1), div_div_div_cancel_right₀ h.nz.1, mul_div_cancel₀ _ hn]
    exact (hμ t).1.2
  · have hmax := log_le_log (norm_pos_iff.mpr (hne t)) (branch_mem (hm t)).1.le
    rw [log_mul (by norm_num) (zero_lt_one.trans h.one).ne'] at hmax
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), hx.u_ge x.k, hx.L_pos, hV t]
  · rw [show V t = _ from rfl, Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith [Complex.abs_im_le_norm e])
  rw [h0, show V t = _ from rfl, add_sub_cancel_right]
  by_cases ht : log ‖μ t‖ ≤ 0.7393*log C.R
  · rw [← hstart]
    apply hp.reentry h hd hx ho hslt hc hm below (by rw [hstart]; linarith) t ht
    rw [(hμ t).2, (hμ 0).2, zero_mul]; exact hw.cone _
  exact hang.trans (by rw [Complex.sub_re, h.coord_re (hne t), h.coord_re hn]; linarith)

end Trial
end Baker

#print axioms Baker.Trial.Perturb.passage
