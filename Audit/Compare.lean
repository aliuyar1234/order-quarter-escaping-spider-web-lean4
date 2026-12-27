module

public import Audit.Drift

/-! Compare a crossing for g with one for Q on a radial reference path.
At the outward step the two increments may have very different sizes;
only the imaginary parts of their logarithms need to be close. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def Directed (d : ℕ) (v : ℂ) := 5 ≤ ‖v‖ → |(Complex.log v).im| ≤ 100*eta d

theorem shift_slope {z w : ℂ} {e : ℝ} (hw : 0 ≤ w.re) (hw' : |w.im| ≤ 0.005)
    (hz : 0 ≤ z.re) (hz' : |z.im| ≤ 0.005) (he : 0 ≤ e) (hs : Slope 0.1 e (z-w)) :
    Slope 0.2 (4*e) (shift z-shift w) := by
  by_cases hn : z = w
  · simp [hn, Slope]; positivity
  let S := rect 0 (max z.re w.re) 0.005
  have h₁ : w ∈ S := ⟨⟨hw, le_max_right _ _⟩, hw'⟩
  have h₂ : z ∈ S := ⟨⟨hz, le_max_left _ _⟩, hz'⟩
  have h (u : ℂ) (hu : u ∈ S) : 0.4 ≤ (deriv shift u).re ∧ (deriv shift u).re ≤ 2 ∧
      |(deriv shift u).im| ≤ 0.05*(deriv shift u).re := by
    have ht : 0.5 ≤ rho u.re := (le_div_iff₀ (by positivity)).mpr
      (by linarith [one_le_exp_iff.mpr hu.1.1])
    have hr := (Complex.abs_re_le_norm _).trans (fraction hu.2).2.2
    have hi := (Complex.abs_im_le_norm _).trans (fraction hu.2).2.2
    rw [Complex.sub_re, Complex.ofReal_re] at hr
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    rw [(shift_deriv hu.2).deriv]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_le.mp hr, (rho_range u.re).2]
  have hf : Expands shift S 0.4 := ⟨convex_rect _ _ _, by norm_num,
    fun _ hu => (shift_deriv hu.2).differentiableAt, fun _ hu => (h _ hu).1⟩
  obtain ⟨u, hu, hq⟩ := chord_projection hf.cv hf.diff h₁ h₂ hn 1
  simp only [mul_one] at hq
  have H := (hs.mul (by norm_num) (by norm_num) he
    (le_trans (by norm_num) (hf.chord h₁ h₂ hn)) (by norm_num) le_rfl
    (hf.cone (fun _ hv => (h _ hv).2.2) h₁ h₂)).1
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn), hq] at H
  exact H.weaken (by norm_num) (mul_le_mul_of_nonneg_right (by linarith [(h u hu).2.1]) he)

namespace Trial

variable {C : Trial} {x : Input} {N : ℕ} {Z U v u b : ℂ} {g : ℂ → ℂ} (h : C.Placed x)
  (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include hd in
theorem sigma_eta : (C.out x 0 0).σ ≤ eta (C.D x) := exp_le_exp.mpr
  (neg_le_neg (rpow_le_rpow_of_exponent_le (hd.one.trans (Nat.cast_le.mpr (C.increases x))) (by norm_num)))

include h hd hx ho hp

theorem Trail.high (hz : C.Trail x g v 0 Z) (hl : log ‖C.X‖ ≤ Z.re) :
    5 ≤ ‖v‖ ∧ ∃ W ∈ C.wing x, 0 ≤ W.re ∧ Z = C.loc C.X + shift W ∧
      C.outward x g W = C.baseLog x + Complex.log v := by
  have hn : v ≠ 0 := by
    intro he; subst v
    rw [hz.origin, h.loc_re h.nz.2] at hl; linarith [h.r_large hd]
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨hw, he, hh⟩ := hs.log hn
  have ht : 100 ≤ (shift (Complex.log s)).re := by
    rw [shift, he]; rw [Complex.add_re, h.loc_re h.nz.2] at hl; linarith [h.r_large hd]
  have hr : 0 ≤ (Complex.log s).re := le_of_not_gt fun hl =>
    (by linarith [(shift_size hw.2).2.2 hl.le])
  refine ⟨?_, _, hw, hr, by rw [shift, he], hh⟩
  have hi := (abs_le.mp (hp.wing_size h hd hx ho hw)).1
  rw [hh, Complex.add_re, Complex.log_re v] at hi
  rw [shift, Complex.log_re] at ht
  linarith [(abs_le.mp (h.base_bounds hd hx).2.1).2, (h.count_bounds hd).1, h.p_big hd,
    (h.degree_bounds hd).2, log_le_sub_one_of_pos (norm_pos_iff.mpr hn),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) C.m) hr,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (C.count x))]

theorem compare_top (hz : C.Trail x g v 0 Z) (hu : C.Trail x (C.Q x) u 0 U)
    (hl : log ‖C.X‖ ≤ Z.re) (hr : log ‖C.X‖ ≤ U.re)
    (hv : Directed (C.D x) v) (hi : (Complex.log u).im = 0) :
    Slope 0.2 (1000*eta (C.D x)) (Z-U) := by
  have hQ : C.Perturb x (C.Q x) 1 := h.fits 0 0
  obtain ⟨ha, z, hZ, hl', rfl, he⟩ := hz.high h hd hx ho hp hl
  obtain ⟨_, w, hW, hr', rfl, he'⟩ := hu.high h hd hx ho hQ hr
  have ht : 0 < eta (C.D x) := exp_pos _
  have hh : Slope 0 (100*eta (C.D x)) (C.outward x g z-C.outward x (C.Q x) w) := by
    rw [he, he', add_sub_add_left_eq_sub, Slope, Complex.sub_im, hi, sub_zero, zero_mul, zero_add]
    exact hv ha
  have hE : ‖C.outward x (C.Q x) z-C.outward x (C.Q x) w -
      (C.outward x g z-C.outward x (C.Q x) w)‖ ≤ 200*eta (C.D x) := by
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    exact (hp.wing_info h hd hx ho hZ).error.trans (mul_le_mul_of_nonneg_left (sigma_eta hd) (by norm_num))
  have h₁ := ((hQ.wing_expands h hd hx ho).pull (by linarith [h.m_large hd]) (by norm_num) le_rfl
    (fun _ hs => (hQ.wing_info h hd hx ho hs).angle) hW hZ le_rfl (by norm_num) (by positivity)
    (hh.move le_rfl zero_le_one hE)).1
  rw [show (0:ℝ) + 2*0.05 = 0.1 by norm_num] at h₁
  rw [add_sub_add_left_eq_sub]
  exact (shift_slope hr' hW.2 hl' hZ.2 (by positivity) h₁).weaken le_rfl (by linarith)

end Trial
end Baker
