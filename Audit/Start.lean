module

public import Audit.Mark

/-! The marked points solve the exact regular equations. At k+1 use
the inner estimate one more time: this includes q=0 when k+1=n+1. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

variable {C : Trial} {x : Input} {N i : ℕ} {b Z W : ℂ} {g : ℂ → ℂ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d)

include h hd in
theorem Trial.Placed.sigma : (C.out x 0 0).σ ≤ epsilon x.d := by
  apply exp_le_exp.mpr; apply neg_le_neg
  have hD := hd.one.trans (Nat.cast_le.mpr (C.increases x))
  exact (rpow_le_self_of_one_le hd.one (by norm_num)).trans
    ((le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0)).trans
      ((h.sq_le hd).trans (rpow_le_rpow_of_exponent_le hD (by norm_num))))

namespace Family

variable (F : Family x) (s : I)

include hd hx

theorem marked (hi : x.k < i) (hj : i ≤ x.n) :
    (F.trial s).Rung x ((F.trial s).Q x) ((F.trial s).mark x i) ((F.trial s).mark x (i+1)) := by
  let C := F.trial s
  have h := F.placed hx hd s
  have hc := F.long hx hd s (by unfold Input.n at hj; omega)
  have hz := (F.mark_range hx hd s hi hj).2.2
  have ha : |(C.mark x (i+1)).im| ≤ 1 := by
    rcases hj.eq_or_lt with rfl | hj
    · change |((F.trial s).mark x _).im| ≤ _
      rw [F.last_mark]
      have hh := F.X_angle hx hd s
      rw [Input.φ, ite_eq_left (by unfold Input.n at hi; omega : 0 < x.q)] at hh
      exact abs_le.mpr ⟨by linarith [abs_le.mp hh], by linarith [abs_le.mp hh]⟩
    linarith [(F.mark_range hx hd s (by omega) (show i+1 ≤ x.n from hj)).2.2.2]
  have hb : |(C.pole x+C.mark x (i+1)).im| ≤ 3 := by
    rw [Complex.add_im]; exact (abs_add_le _ _).trans (by linarith [(F.pole_angle hx hd s).2])
  refine ⟨hz, ?_⟩
  rw [← small_sheet (F.marked_phase hx hd s hi hj), ← small_sheet hb,
    (hc.info h hd hx (h.fits 0 0) hz).exp, (h.pole_shift hd hx _).1,
    Trial.mark, Trial.mark, h.unloc (F.start_ne hx hd s (by omega)),
    h.unloc (F.start_ne hx hd s (by omega)), Trial.start, Trial.start, Function.iterate_succ_apply']

theorem close_rung (hi : x.k < i) (hj : i ≤ x.n) (hp : (F.trial s).Perturb x g b)
    (hz : (F.trial s).Rung x g Z W) (hw : ‖W-(F.trial s).mark x (i+1)‖ ≤ epsilon x.d/2) :
    ‖Z-(F.trial s).mark x i‖ ≤ epsilon x.d/2 := by
  have h := F.placed hx hd s
  have hc := F.long hx hd s (by unfold Input.n at hj; omega)
  have hm := F.marked hx hd s hi hj
  have hh := (hc.expands h hd hx (h.fits 0 0)).bound hm.1 hz.1
  let C := F.trial s
  have hu := hh.trans (norm_sub_le_norm_sub_add_norm_sub _ (C.regular x g Z) _)
  have he := (hc.info h hd hx hp hz.1).error
  rw [norm_sub_rev _ (C.regular x g Z), hz.2, hm.2, add_sub_add_left_eq_sub] at hu
  rw [hz.2] at he
  linarith [h.sigma hd, mul_le_mul_of_nonneg_right hd.big (norm_nonneg (Z-C.mark x i)),
    show 0 < epsilon x.d from exp_pos _]

theorem next_error : ∃ w : ℂ, ‖w‖ ≤ epsilon x.d/2 ∧
    (F.trial s).start x (x.k+1) = x.model (F.trial s).t (x.k+1) * Complex.exp w := by
  let C := F.trial s
  let z := C.start x x.k
  have h := F.placed hx hd s
  have hs := F.scaled s
  have hn : x.k ≤ x.n := Nat.le_add_right _ _
  have hi := C.innerQ x
  obtain ⟨u, hu, he⟩ := hi.strip h hx hd hs 0 hn (by simp) (by simp; linarith [h.r_large hd])
  simp only [Complex.exp_zero, mul_one, mul_zero, zero_add] at he
  change z = _ at he
  have hu' := hu.trans (hx.errors hd hn)
  have hp := zero_lt_one.trans_le hd.one
  have hd' : x.d*‖u‖ ≤ epsilon x.d / 10000 := by
    apply (mul_le_mul_of_nonneg_left hu' hp.le).trans
    apply le_trans _ (hx.small_log hd (by norm_num : (0.1:ℝ) ≤ 0.1))
    rw [← log_le_iff_le_exp (by positivity), log_mul hp.ne' (exp_pos _).ne', log_exp]
    have ht := hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 1)
    rw [rpow_one] at ht; linarith [hx.L_ge, hd.big]
  have hs' := (Complex.abs_re_le_norm u).trans (hu'.trans (exp_le_one_iff.mpr (by linarith [hx.L_pos])))
  have he' : ‖z‖ = exp (x.u x.k + u.re) := by
    rw [he, norm_mul, Input.model_norm hx, Complex.norm_exp, exp_add]
  have hl : exp (x.L/2) ≤ ‖z‖ := by
    rw [he', exp_le_exp]; linarith [hx.L_ge, hd.big, abs_le.mp hs', hx.u_ge x.k]
  have hb : ‖z‖ ≤ C.R^(0.74:ℝ) := by
    rw [he', rpow_def_of_pos (zero_lt_one.trans h.one), exp_le_exp]
    linarith [hs.at_k hx hd F.active, h.r_large hd, abs_le.mp hs']
  have ht := hx.small_log hd (by norm_num : (0.1:ℝ) ≤ 0.35)
  obtain ⟨hs', hv⟩ := log_near_one (hi.monomial h hx hd hl hb)
    (by linarith [Input.Legal.eps_tube hd, Input.Legal.tube_small hd])
  let v := C.Q x z / (C.rot*x.a*z^x.d)
  have hz : z ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le hl)
  have hr : C.rot ≠ 0 := Complex.exp_ne_zero _
  refine ⟨x.d*u+Complex.log v, (norm_add_le _ _).trans ?_, ?_⟩
  · rw [norm_mul, Complex.norm_natCast]; unfold v
    linarith [show 0 < epsilon x.d from exp_pos _]
  have heq : C.start x (x.k+1) = C.rot*x.a*z^x.d * Complex.exp (Complex.log v) := by
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hs'),
      mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hr hx.nz) (pow_ne_zero _ hz)), Trial.start,
      Function.iterate_succ_apply']
    rfl
  change C.start x (x.k+1) = _
  rw [heq, he, mul_pow, Input.model, Complex.exp_add, Complex.exp_natCast_mul]
  change C.rot*x.a*_ * _ = C.rot*x.a*_ * _; ring

end Family
end Baker
