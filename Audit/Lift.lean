module

public import Audit.Height

/-! For positive q the angle of X excludes it from the entire lane.
Rungs are relations, retaining the actual sheet equation at every step. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

variable {C : Trial} {x : Input} {N : ℕ} {Z W : ℂ}

theorem Family.long (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I) (hq : 0 < x.q) :
    (F.trial s).Corridor x ((F.trial s).roof x) := by
  let C := F.trial s
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  refine ⟨(h.short hd hx ho).low.trans ((h.short hd hx ho).high), le_rfl, fun Z hz => ?_⟩
  let u := Z-C.loc C.X
  have hu : 0.68 ≤ -u.im ∧ -u.im ≤ 0.72 := by
    have hi := F.X_angle hx hd s
    rw [Input.φ, ite_eq_left hq] at hi
    unfold u; rw [Complex.sub_im]; constructor <;> linarith [abs_le.mp hi, abs_le.mp hz.2]
  have hi : sin u.im ≤ -0.3 := by
    have hh := mul_le_sin (by linarith : 0 ≤ -u.im) (by linarith [two_le_pi])
    rw [sin_neg] at hh
    linarith [mul_le_mul_of_nonneg_right (show (0.5:ℝ) ≤ 2/π from
      (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])) (by linarith : 0 ≤ -u.im)]
  have he : C.west Z/C.X = Complex.exp u := by
    rw [show u = _ from rfl, Complex.exp_sub, Trial.loc, Complex.exp_log
      (div_ne_zero h.nz.2 (neg_ne_zero.mpr h.nz.1)), Trial.west, div_div_eq_mul_div, mul_comm]
  have ht : 0.3*exp u.re ≤ (1-C.west Z/C.X).im := by
    rw [he, Complex.sub_im, Complex.one_im, Complex.exp_im]
    linarith [mul_le_mul_of_nonneg_left hi (exp_pos u.re).le]
  refine ⟨?_, Complex.mem_slitPlane_iff.mpr (.inr (ne_of_gt <| lt_of_lt_of_le (by positivity) ht))⟩
  have hp := norm_pos_iff.mpr h.nz.2
  have hh := ht.trans (Complex.im_le_norm _)
  rw [← Complex.norm_exp, ← he, norm_sub_rev, div_sub_one h.nz.2, norm_div, norm_div,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hp] at hh
  have hb := norm_sub_norm_le C.X (C.west Z)
  rw [norm_sub_rev] at hb
  change (C.R+‖C.west Z‖)/10 ≤ ‖C.west Z-C.X‖
  linarith [h.distant, norm_nonneg (C.west Z)]

namespace Trial

def strip (C : Trial) (x : Input) := C.lane x (C.roof x)
def Rung (C : Trial) (x : Input) (g : ℂ → ℂ) (Z W : ℂ) :=
  Z ∈ C.strip x ∧ C.regular x g Z = C.pole x + W

def rise (C : Trial) (x : Input) (g : ℂ → ℂ) := C.summit x g - C.pole x
def alt (C : Trial) (Z : ℂ) := log C.R + Z.re

variable {b : ℂ} {g : ℂ → ℂ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)
  (ho : C.Output x) (hp : C.Perturb x g b) (hc : C.Corridor x (C.roof x))

theorem Output.pos (ho : C.Output x) : 0 < C.roof x := zero_lt_one.trans_le (ho.Y_large.le.trans ho.B_large)

theorem strip_iff : Z ∈ C.strip x ↔ x.L ≤ C.alt Z ∧ C.alt Z ≤ log (C.roof x) ∧ |Z.im| ≤ 0.005 := by
  simp only [strip, lane, rect, mem_ofPred, mem_Icc, alt, sub_le_iff_le_add', le_sub_iff_add_le', and_assoc]

include h hd hx

theorem Placed.pole_shift (W : ℂ) : Complex.exp (C.pole x + W) = C.west W/C.basis x ∧
    (C.pole x+W).re+log ‖C.basis x‖ = C.alt W := by
  have hb := h.basis_ne hd hx
  rw [Complex.exp_add, pole, Complex.exp_log (div_ne_zero (neg_ne_zero.mpr h.nz.1) hb), west,
    div_mul_eq_mul_div, Complex.add_re, Complex.log_re, norm_div, norm_neg,
    log_div (norm_ne_zero_iff.mpr h.nz.1) (norm_ne_zero_iff.mpr hb), alt, R]
  exact ⟨rfl, by ring⟩

include hp

include ho in
theorem Perturb.rise : C.west (C.rise x g) = g C.h ∧ C.alt (C.rise x g) = log ‖g C.h‖ := by
  have hh := h.pole_shift hd hx (C.rise x g)
  rw [Trial.rise, add_sub_cancel, (hp.summit h hd hx ho).2.1, (hp.summit h hd hx ho).2.2,
    sub_add_cancel, div_left_inj₀ (h.basis_ne hd hx)] at hh
  exact ⟨hh.1.symm, hh.2.symm⟩

include hc in
theorem Rung.apply (hz : C.Rung x g Z W) : g (C.west Z) = C.west W := by
  have he := (hc.info h hd hx hp hz.1).exp
  rw [hz.2, (h.pole_shift hd hx W).1, div_left_inj₀ (h.basis_ne hd hx)] at he
  exact he.symm

end Trial
end Baker
