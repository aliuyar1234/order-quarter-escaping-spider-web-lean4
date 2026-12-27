module

public import Audit.Passage

/-! Narrow positive cones, used for the two rays through ±h. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

theorem narrow_precise : narrow ≤ 1e-12 := by
  rw [narrow, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _),
    show (100000000:ℝ) = 50000000 + 50000000 by norm_num, exp_add]
  nlinarith [pow_le_pow_left₀ (by norm_num) (add_one_le_exp (50000000:ℝ)) 2]

def Pale (w : ℂ) := |w.im| ≤ 1e-9 * w.re

namespace Pale

variable {w z : ℂ}

theorem add (hw : Pale w) (hz : Pale z) : Pale (w+z) := by
  unfold Pale at *
  rw [Complex.add_im, Complex.add_re]; linarith [abs_add_le w.im z.im]

theorem re_nonneg (hw : Pale w) : 0 ≤ w.re := by unfold Pale at hw; linarith [abs_nonneg w.im]

theorem near (hz : ‖z-1‖ ≤ 1e-10) : Pale z ∧ 0 < z.re := by
  have hr := (Complex.abs_re_le_norm _).trans hz
  have hi := (Complex.abs_im_le_norm _).trans hz
  rw [Complex.sub_re, Complex.one_re] at hr
  rw [Complex.sub_im, Complex.one_im, sub_zero] at hi
  unfold Pale; constructor <;> linarith [(abs_le.mp hr).1]

theorem scale (hz : Pale z) {t : ℝ} (ht : 0 ≤ t) : Pale (z*t) := by
  unfold Pale at *
  rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    mul_zero, sub_zero, abs_mul, abs_of_nonneg ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz ht

theorem norm_mono (hz : Pale z) (hw : Pale (w-z)) : ‖z‖ ≤ ‖w‖ := by
  have h (u : ℂ) (hu : Pale u) : |u.im| ≤ u.re := by
    have := hu.re_nonneg; unfold Pale at hu; linarith
  have hn := mul_le_mul (h z hz) (h _ hw) (abs_nonneg _) hz.re_nonneg
  rw [← abs_mul] at hn
  have hl := (abs_le.mp hn).1
  rw [Complex.sub_im, Complex.sub_re] at hl
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg (w.re-z.re), sq_nonneg (w.im-z.im)]

theorem normalized (hz : Pale z) (hn : z ≠ 0) : ‖z/‖z‖ - 1‖ ≤ 2e-9 := by
  have h₁ : ‖z‖ ≤ z.re + |z.im| := by
    simpa [abs_of_nonneg hz.re_nonneg] using Complex.norm_le_abs_re_add_abs_im z
  have h₂ := (abs_le.mp (Complex.abs_re_le_norm z)).2
  rw [div_sub_one (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)), norm_div,
    Complex.norm_real, norm_of_nonneg (norm_nonneg _), div_le_iff₀ (norm_pos_iff.mpr hn)]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  unfold Pale at hz; linarith

theorem ratio (hz : Pale z) (hw : Pale w) (hn : z ≠ 0) (hm : w ≠ 0) :
    |(Complex.log (z/w)).im| ≤ 1e-8 := by
  let a := z / (‖z‖ : ℂ)
  let b := w / (‖w‖ : ℂ)
  have hn' := norm_pos_iff.mpr hn
  have hm' := norm_pos_iff.mpr hm
  have hb : ‖b‖ = 1 := by
    rw [show b = _ from rfl, norm_div, Complex.norm_real, norm_of_nonneg hm'.le, div_self hm'.ne']
  have he : ‖a/b-1‖ ≤ 4e-9 := by
    rw [div_sub_one (norm_ne_zero_iff.mp (by rw [hb]; norm_num)), norm_div, hb, div_one]
    exact (norm_sub_le_norm_sub_add_norm_sub a 1 b).trans (by
      rw [norm_sub_rev 1]; linarith [show ‖a-1‖ ≤ 2e-9 from hz.normalized hn,
        show ‖b-1‖ ≤ 2e-9 from hw.normalized hm])
  have hh := log_near_one he (by norm_num)
  let Z : ℂ := Complex.log (a/b) + (log (‖z‖/‖w‖) : ℝ)
  have hi : |Z.im| ≤ 1e-8 := by
    rw [show Z = _ from rfl, Complex.add_im, Complex.ofReal_im, add_zero]
    linarith [Complex.abs_im_le_norm (Complex.log (a/b))]
  have hx : Complex.exp Z = z/w := by
    rw [show Z = _ from rfl, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hh.1),
      ← Complex.ofReal_exp, exp_log (div_pos hn' hm'), Complex.ofReal_div]
    unfold a b
    have := Complex.ofReal_ne_zero.mpr hn'.ne'
    have := Complex.ofReal_ne_zero.mpr hm'.ne'
    field_simp
  rw [← hx, Complex.log_exp (by linarith [(abs_le.mp hi).1, two_le_pi])
    (by linarith [(abs_le.mp hi).2, two_le_pi])]
  exact hi

theorem increment {l r : ℝ} {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hd : ∀ t ∈ Icc l r, Pale (deriv F t)) {s t : ℝ} (hs : l ≤ s) (ht : t ≤ r) (hst : s ≤ t) :
    Pale (F t - F s) := by
  have mono (c : ℂ) (hc : ∀ z, Pale z → 0 ≤ (z*c).re) : (F s*c).re ≤ (F t*c).re := by
    have hder (v : ℝ) : HasDerivAt (fun u : ℝ => (F u*c).re) (deriv F v*c).re v :=
      ((hf v).hasDerivAt.mul_const c).real_of_complex
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
      (fun u _ => (hder u).continuousAt.continuousWithinAt)
      (fun u _ => (hder u).differentiableAt.differentiableWithinAt) _
      ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
    intro u hu; rw [(hder u).deriv]; exact hc _ (hd _ (interior_subset hu))
  have h₁ := mono (1e-9 + Complex.I) (fun z hz => by
    norm_num [Complex.mul_re]; linarith [(abs_le.mp hz).2])
  have h₂ := mono (1e-9 - Complex.I) (fun z hz => by
    norm_num [Complex.mul_re]; linarith [(abs_le.mp hz).1])
  norm_num [Complex.mul_re] at h₁ h₂
  rw [Pale, Complex.sub_im, Complex.sub_re, abs_le]; constructor <;> linarith

end Pale

theorem Input.sector_of_log {x : Input} {z V : ℂ} (hv : V ≠ 0)
    (hl : exp (2*x.d*x.L) < ‖z‖) (hu : ‖z‖ < 2*‖V‖)
    (ha : |(Complex.log (z/V)).im| < 0.6) : z ∈ x.sector V := by
  have hn := (exp_pos _).trans hl
  refine ⟨Complex.log (z/V), ⟨?_, ?_, ha⟩, ?_⟩
  · rw [Complex.log_re, norm_div, log_div hn.ne' (norm_ne_zero_iff.mpr hv), sub_add_cancel]
    exact (lt_log_iff_exp_lt hn).mpr hl
  · rw [Complex.log_re, norm_div]; exact log_lt_log (div_pos hn (norm_pos_iff.mpr hv))
      ((div_lt_iff₀ (norm_pos_iff.mpr hv)).mpr hu)
  · exact (congrArg (· * V) (Complex.exp_log (div_ne_zero (norm_pos_iff.mp hn) hv))).trans
      (div_mul_cancel₀ _ hv)

end Baker
