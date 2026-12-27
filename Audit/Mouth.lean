module

public import Audit.Lift

/-! The radius estimate has coefficient D, not a constant times D:
it is iterated q+1 times. For the reverse estimate on the lane,
integrate horizontally from the circle of radius 4R. -/

@[expose] public noncomputable section

open Real Set Metric

namespace Baker.Trial

variable {C : Trial} {x : Input} {N : ℕ} {z b Z W : ℂ} {g : ℂ → ℂ} (h : C.Placed x)
  (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)
  (hc : C.Corridor x (C.roof x))

include h hd hx hp

theorem Perturb.crude (hl : x.L ≤ log ‖z‖) (hn : z ≠ 0) (hu : ‖z‖ ≤ C.roof x) :
    log ‖g z‖ + 6 ≤ C.D x * (log ‖z‖ + 6) := by
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  have h1 : 1 ≤ r := ((log_pos_iff hr.le).mp (hx.L_pos.trans_le hl)).le
  have hD := (h.degree_bounds hd).1
  have hR : log C.R ≤ C.p := by
    linarith [h.x_room hd, mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le, h.one]
  have hd' := zero_lt_one.trans_le hd.one
  have hb (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) :
      ‖deriv g w‖ ≤ 2*(x.d*‖x.a‖*(2*r)^(C.D x - 1)) := by
    obtain ⟨e, _, he, heq⟩ := hp.err
    rw [mem_closedBall, dist_zero_right] at hw
    have hh : ‖1 + e w‖ ≤ 2 := by
      have ht := (he w (hw.trans hu)).trans (delta_le_sigma hd)
      have hv := norm_add_le (1:ℂ) (e w)
      rw [norm_one] at hv; linarith [sigma_small (C := C) hd]
    have ha : (∏ j, ‖w - x.roots j‖) ≤ (2*r)^(x.d-1) := by
      have hi (j) : ‖w-x.roots j‖ ≤ 2*r := by
        have hs := (hx.old j).trans ((le_log_iff_exp_le hr).mp
          (show x.L/10 ≤ log r by linarith [hx.L_pos]))
        linarith [norm_sub_le w (x.roots j)]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (w-x.roots j))
        (fun j _ => hi j)
    have hf (a : ℂ) (hu : 1 ≤ ‖a‖) : ‖1-w/a‖ ≤ 2*r := by
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_div]; linarith [div_le_self (norm_nonneg w) hu]
    rw [heq, h.derivative, norm_mul, norm_mul, hp.unit, one_mul, mul_comm]
    refine mul_le_mul hh ?_ (norm_nonneg _) (by norm_num)
    rw [Q', Input.P', norm_mul, norm_mul, C.unit, one_mul, norm_mul, norm_mul,
      Complex.norm_natCast, norm_prod, norm_mul, left, right, Factor.val, Factor.val, norm_pow,
      norm_pow, D, Nat.add_sub_cancel, pow_add, pow_add, mul_assoc ((x.d:ℝ)*‖x.a‖),
      mul_assoc ((2*r)^(x.d-1))]
    have hv : 1 ≤ ‖C.h‖ := h.one.le
    have hv' := h.one.le.trans h.distant
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hf _ hv) _) (pow_le_pow_left₀ (norm_nonneg _) (hf _ hv') _)
      (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity)
  have hh := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => hp.entire w) hb (mem_closedBall_self hr.le) (show z ∈ closedBall (0:ℂ) r by simp [r])
  rw [hp.zero, sub_zero, sub_zero] at hh
  have hn' := norm_pos_iff.mpr hx.nz
  by_cases hg : g z = 0
  · rw [hg, norm_zero, log_zero]
    linarith [h.p_big hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.D x)) (hx.L_pos.le.trans hl)]
  have hh' := log_le_log (norm_pos_iff.mpr hg) hh
  change _ ≤ log (2*(x.d*‖x.a‖*(2*r)^(C.D x-1))*r) at hh'
  rw [log_mul (by positivity) hr.ne', log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity), log_mul hd'.ne' hn'.ne', log_pow,
    log_mul (by norm_num) hr.ne', Nat.cast_sub (by unfold D; omega), Nat.cast_one] at hh'
  change _ + _ ≤ C.D x * (log r + 6)
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (C.D x)),
    h.r_d hd, h.r_big hd, h.p_big hd, hx.upper, (abs_le.mp hx.lead).2, log_le_sub_one_of_pos hd']

include ho hc

theorem Corridor.remote_growth (hz : Z ∈ C.strip x) (hr : 10 ≤ Z.re) :
    C.D x / 4 * Z.re ≤ log ‖g (C.west Z)‖ := by
  let a := log 4
  let U := Z - ↑(Z.re-a)
  have hu : U.re = a := by simp [U]
  have hl : 0 ≤ a := log_nonneg (by norm_num)
  have ha : a ≤ 3 := by unfold a; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  let S := rect 0 (log (C.roof x)-log C.R) 0.005
  have sub : S ⊆ C.strip x := by
    intro v hv
    refine ⟨⟨?_, hv.1.2⟩, hv.2⟩
    unfold Input.L; linarith [hv.1.1, h.r_big hd, h.r_large hd, hx.upper]
  have hz' : Z ∈ S := ⟨⟨by linarith, hz.1.2⟩, hz.2⟩
  have hu' : U ∈ S := ⟨⟨by rwa [hu], by linarith [hz.1.2]⟩, by simpa [U] using hz.2⟩
  have hd' : 0 < (C.D x:ℝ) := by unfold D; positivity
  have he : Expands (C.regular x g) S (0.4*C.D x) := by
    refine ⟨convex_rect _ _ _, by positivity, fun z hv => (hc.info h hd hx hp (sub hv)).diff, fun z hv => ?_⟩
    have ht : 0.5 ≤ rho z.re := (le_div_iff₀ (by positivity)).mpr (by linarith [one_le_exp_iff.mpr hv.1.1])
    apply le_trans _ (hc.info h hd hx hp (sub hv)).lower
    rw [weight]; linarith [(h.degree_bounds hd).2,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) C.p), hd.one]
  have hne : Z ≠ U := fun e => (show U.re < Z.re by linarith).ne (congrArg Complex.re e.symm)
  have hu₄ : ‖C.west U‖ = 4*C.R := by
    rw [C.west_norm, hu, show a = _ from rfl, exp_log (by norm_num), mul_comm]
  have hv := log_le_log (show 0 < 2 * ‖g C.h‖ from mul_pos two_pos
    (norm_pos_iff.mpr (hp.critical_log h hd hx ho).1)) (hp.outer_circle h hd hx ho hu₄).le
  rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr (hp.critical_log h hd hx ho).1)] at hv
  have hh := mul_le_mul_of_nonneg_right (he.chord hu' hz' hne) (show 0 ≤ Z.re-a by linarith)
  have heq := congrArg Complex.re (div_mul_cancel₀ (C.regular x g Z-C.regular x g U) (sub_ne_zero.mpr hne))
  rw [Complex.mul_re, Complex.sub_im, show U.im = Z.im by simp [U], sub_self, mul_zero,
    sub_zero, Complex.sub_re, hu, Complex.sub_re, (hc.info h hd hx hp hz).real,
    (hc.info h hd hx hp (sub hu')).real] at heq
  linarith [mul_le_mul_of_nonneg_left ha hd'.le, mul_le_mul_of_nonneg_left hr hd'.le,
    log_nonneg one_le_two, (hp.critical_log h hd hx ho).2.1,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) x.d) (log_pos h.one).le]

end Baker.Trial
