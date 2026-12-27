module

public import Audit.Start

/-! Near the initial orbit (except at n), and far beyond X (except at
the crossing itself), the entire chord lies in a thinner derivative cone.
Here q times the loss still tends to zero. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def Input.fine (x : Input) := 100000000 / (x.d:ℝ)

variable {C : Trial} {x : Input} {N j : ℕ} {b Z W : ℂ} {g : ℂ → ℂ}

theorem Input.Legal.fine (hx : x.Legal N) (hd : Large x.d) (hj : j ≤ x.q+1) :
    (j:ℝ)*x.fine ≤ 0.001 := by
  have hh := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) x.q) hd.logLo).trans (hx.q_range hd)
  have ht : 1000000000000 * (x.d:ℝ)^(1/4:ℝ) ≤ x.d := by
    apply (mul_le_mul_of_nonneg_right hd.enormous (by positivity : 0 ≤ (x.d:ℝ)^(1/4:ℝ))).trans
    rw [← rpow_add (zero_lt_one.trans_le hd.one)]; exact rpow_le_self_of_one_le hd.one (by norm_num)
  have hi : (j:ℝ) ≤ (x.q:ℝ)+1 := by exact_mod_cast hj
  have hl := hd.gap.trans (rpow_le_rpow_of_exponent_le hd.one (by norm_num : (0.01:ℝ) ≤ 1/4))
  rw [Input.fine, ← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hd.one)]; linarith

private theorem almost {z a : ℂ} {p : ℝ} (hz : z ≠ 0) (hp : 1 ≤ p) (ha : 2*p*‖a‖ ≤ ‖z‖) :
    ‖(z-0)/(z-a) - (↑(1:ℝ):ℂ)‖ ≤ 1/p := by
  have hh := norm_sub_norm_le z a
  have h1 := le_mul_of_one_le_left (norm_nonneg a) hp
  have hn : 0 < ‖z-a‖ := by linarith [norm_pos_iff.mpr hz]
  rw [sub_zero, Complex.ofReal_one, div_sub_one (norm_pos_iff.mp hn), sub_sub_cancel, norm_div,
    div_le_div_iff₀ hn (zero_lt_one.trans_le hp)]
  linarith

namespace Trial

variable (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (hp : C.Perturb x g b)
  (hc : C.Corridor x (C.roof x))

include h hd hx hp hc

theorem Corridor.fine (hz : Z ∈ C.strip x) (hr : Z.re ≤ -0.5*log C.R ∨ log ‖C.X‖ ≤ Z.re) :
    |(deriv (C.regular x g) Z).im| ≤ x.fine*(deriv (C.regular x g) Z).re := by
  let z := C.west Z
  have hn : z ≠ 0 := h.west_ne _
  have h₀ (i) : ‖(z-0)/(z-x.roots i) - (↑(1:ℝ):ℂ)‖ ≤ 1/x.d := by
    apply almost hn hd.one
    have hl := hx.old_cost hd
    rw [← mul_div_assoc, div_le_iff₀ (exp_pos _)] at hl
    apply le_trans _ (h.west_range ((exp_pos _).trans_le hc.low) hz).1
    apply (mul_le_mul_of_nonneg_left (hx.old i) (by positivity : 0 ≤ 2*(x.d:ℝ))).trans
    change 2*x.d*exp (x.L/10) ≤ _
    linarith [mul_le_mul_of_nonneg_right narrow_small (exp_pos x.L).le, exp_pos x.L]
  have h1 : 1 ≤ (C.p:ℝ) := by linarith [h.p_big hd]
  have h2 := zero_lt_one.trans_le h1
  have ha : ∃ u : ℝ, ‖(z-0)/(z-C.h) - u‖ ≤ 1/C.p ∧ ‖(z-0)/(z-C.X) - u‖ ≤ 1/C.p := by
    rcases hr with hl | hl
    · have he : 10*rho Z.re ≤ 1/C.p := by
        apply (mul_le_mul_of_nonneg_left (div_le_self (exp_pos Z.re).le
          (show 1 ≤ 1+exp Z.re by linarith [exp_pos Z.re])) (by norm_num : (0:ℝ) ≤ 10)).trans
        rw [le_div_iff₀ h2, ← log_le_log_iff (by positivity) zero_lt_one, log_mul (by positivity) h2.ne',
          log_mul (by norm_num) (exp_pos _).ne', log_exp, log_one]
        linarith [(h.log_p hd).2, h.r_large hd, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
      refine ⟨0, ?_, ?_⟩ <;> rw [Complex.ofReal_zero, sub_zero, sub_zero]
      · have hh := norm_sub_norm_le (z/(z-C.h)) (rho Z.re : ℂ)
        rw [Complex.norm_real, norm_of_nonneg (rho_range _).1.le] at hh
        linarith [h.west_inner hz.2, (rho_range Z.re).1]
      exact (hc.west_outer h hz).trans he
    have hh : 2*(C.p:ℝ) ≤ C.R := by
      rw [← log_le_log_iff (by positivity) (zero_lt_one.trans h.one), log_mul (by norm_num) h2.ne']
      linarith [(h.log_p hd).2, h.r_large hd, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hu : 2*C.p*‖C.X‖ ≤ ‖z‖ := by
      rw [show z = _ from rfl, C.west_norm]
      exact mul_le_mul hh ((log_le_iff_le_exp (norm_pos_iff.mpr h.nz.2)).mp hl)
        (norm_nonneg _) (zero_lt_one.trans h.one).le
    exact ⟨1, almost hn h1 ((mul_le_mul_of_nonneg_left h.distant (by positivity)).trans hu), almost hn h1 hu⟩
  obtain ⟨u, h₁, h₂⟩ := ha
  have ht := (Complex.abs_im_le_norm _).trans (tilt_bound h₀ h₁ h₂)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at ht
  have hb : ↑(x.d-1:ℕ)*(1/(x.d:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hd.one), one_mul, mul_one]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [mul_one_div_cancel h2.ne'] at ht
  have hm : (C.m:ℝ)*(1/C.p) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ h2]; linarith [C.m_bounds.2]
  have hi := hc.info h hd hx hp hz
  have hu := (Complex.abs_im_le_norm _).trans hi.approx
  rw [Complex.sub_im] at hu
  have hv : |(deriv (C.regular x g) Z).im| ≤ 10000010 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hu, abs_le.mp ht]
  apply hv.trans
  rw [Input.fine, div_mul_eq_mul_div, le_div_iff₀ (zero_lt_one.trans_le hd.one)]
  linarith [(hc.expands h hd hx hp).lower _ hz, hd.big]

end Trial
end Baker
