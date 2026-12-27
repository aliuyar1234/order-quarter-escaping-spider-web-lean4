module

public import Audit.Fine

/-! Chord calculus. The two-sided cone permits comparison of different
crossings, where neither endpoint need have the greater log radius. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def Slope (b e : ℝ) (z : ℂ) := |z.im| ≤ b*|z.re|+e

variable {u v w z : ℂ} {b c e E A : ℝ}

theorem Slope.weaken (h : Slope b e z) (hb : b ≤ c) (he : e ≤ E) : Slope c E z :=
  le_trans h (add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) he)

theorem Slope.move (h : Slope b e z) (hb : 0 ≤ b) (hb' : b ≤ 1) (hz : ‖w-z‖ ≤ E) :
    Slope b (e+2*E) w := by
  have hr := (Complex.abs_re_le_norm _).trans hz
  have hi := (Complex.abs_im_le_norm _).trans hz
  rw [Complex.sub_re, abs_sub_comm] at hr
  rw [Complex.sub_im] at hi
  unfold Slope at *
  linarith [abs_sub_abs_le_abs_sub w.im z.im, mul_le_mul_of_nonneg_left
    ((abs_sub_abs_le_abs_sub z.re w.re).trans hr) hb, mul_le_mul_of_nonneg_right hb' ((norm_nonneg _).trans hz)]

theorem Slope.mul (h : Slope b e z) (hb : 0 ≤ b) (hb' : b ≤ 0.5) (he : 0 ≤ e)
    (hu : 0 ≤ u.re) (hc : 0 ≤ c) (hc' : c ≤ 0.05) (hi : |u.im| ≤ c*u.re) :
    Slope (b+2*c) (2*u.re*e) (u*z) ∧ (0 ≤ z.re → e = 0 → 0 ≤ (u*z).re) := by
  have h₁ := abs_sub_abs_le_abs_sub (u.re*z.re) (u.im*z.im)
  have h₂ := abs_add_le (u.re*z.im) (u.im*z.re)
  rw [abs_mul, abs_mul, abs_of_nonneg hu] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left (show |z.im| ≤ _ from h) hu
  have h₄ := mul_le_mul_of_nonneg_right hi (abs_nonneg z.re)
  have h₅ := mul_le_mul hi ((show |z.im| ≤ _ from h).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hb' (abs_nonneg _)) _)) (abs_nonneg _) (by positivity)
  have h₆ : |u.im| * |z.im| ≤ c*u.re*|z.re| + u.re*e := by
    linarith [mul_le_mul_of_nonneg_right hc' (mul_nonneg hu he),
      mul_nonneg (mul_nonneg hc hu) (abs_nonneg z.re), mul_nonneg hu he]
  constructor
  · rw [Slope, Complex.mul_im, Complex.mul_re]
    have ht := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b+2*c by positivity)
    have hh := mul_le_of_le_one_left (mul_nonneg (abs_nonneg u.im) (abs_nonneg z.im))
      (by linarith : b+2*c ≤ 1)
    linarith
  intro hz he'
  rw [Complex.mul_re, sub_nonneg]
  rw [he', mul_zero, abs_of_nonneg hz] at h₆
  apply (le_abs_self _).trans
  rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right hc' (mul_nonneg hu hz), mul_nonneg hu hz]

theorem Expands.pull {F : ℂ → ℂ} {S : Set ℂ} (h : Expands F S A)
    (ha : 10 ≤ A) (hc : 0 ≤ c) (hc' : c ≤ 0.05)
    (hi : ∀ v ∈ S, |(deriv F v).im| ≤ c*(deriv F v).re)
    (hw : w ∈ S) (hz : z ∈ S) (hb : 0 ≤ b) (hb' : b ≤ 0.5) (he : 0 ≤ e)
    (hv : Slope b e (F z-F w)) : Slope (b+2*c) (e/4) (z-w) ∧
      (0 ≤ (F z-F w).re → e = 0 → 0 ≤ (z-w).re) := by
  by_cases hn : z = w
  · simp [hn, Slope]; positivity
  let u := (F z-F w)/(z-w)
  have hl : 10 ≤ u.re := ha.trans (h.chord hw hz hn)
  have hu : u ≠ 0 := by intro eq; rw [eq, Complex.zero_re] at hl; norm_num at hl
  have h₁ := Complex.normSq_pos.mpr hu
  have h₂ : 0 ≤ u⁻¹.re := by rw [Complex.inv_re]; exact div_nonneg (by linarith) h₁.le
  have h₃ : |u⁻¹.im| ≤ c*u⁻¹.re := by
    rw [Complex.inv_im, Complex.inv_re, abs_div, abs_neg, abs_of_pos h₁, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.cone hi hw hz) h₁.le
  have h₄ : u⁻¹.re ≤ 1/10 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (hl.trans (Complex.re_le_norm _))
  have heq : u⁻¹*(F z-F w) = z-w := by
    rw [inv_mul_eq_div, div_eq_iff hu, mul_comm, show u = _ from rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
  have hh := hv.mul hb hb' he h₂ hc hc' h₃
  rw [heq] at hh
  exact ⟨hh.1.weaken le_rfl (by linarith [mul_le_mul_of_nonneg_right h₄ he]), hh.2⟩

theorem Expands.oriented {F : ℂ → ℂ} {S : Set ℂ} (h : Expands F S A)
    (ha : 10 ≤ A) (hc : 0 ≤ c) (hc' : c ≤ 0.05)
    (hi : ∀ v ∈ S, |(deriv F v).im| ≤ c*(deriv F v).re)
    (hw : w ∈ S) (hz : z ∈ S) (hb : 0 < b) (hb' : b ≤ 0.5)
    (hv : |(F z-F w).im| ≤ b*(F z-F w).re) : |(z-w).im| ≤ (b+2*c)*(z-w).re := by
  have hl : 0 ≤ (F z-F w).re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hv) hb
  have hh := h.pull ha hc hc' hi hw hz hb.le hb' le_rfl (by rwa [Slope, abs_of_nonneg hl, add_zero])
  simpa only [Slope, abs_of_nonneg (hh.2 hl rfl), zero_div, add_zero] using hh.1

end Baker
