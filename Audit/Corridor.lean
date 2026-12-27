module

public import Audit.Chart

/-! The regular sector is centered on -h. We use the same chart up to
4R for the ray exclusion and, with angular separation from X, up to B'. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def rho (r : ℝ) := exp r / (1 + exp r)

theorem rho_range (r : ℝ) : 0 < rho r ∧ rho r ≤ 1 := by
  unfold rho; exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem exp_direction {Z : ℂ} (hi : |Z.im| ≤ 0.005) :
    ‖Complex.exp Z - exp Z.re‖ ≤ 0.01 * exp Z.re := by
  have h := Complex.norm_exp_sub_one_le (x := Z.im*Complex.I) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]; linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] at h
  have he : Complex.exp Z = (exp Z.re:ℂ) * Complex.exp (Z.im*Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [he, ← mul_sub_one, norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem fraction {Z : ℂ} (hi : |Z.im| ≤ 0.005) :
    1 + Complex.exp Z ∈ Complex.slitPlane ∧
    0.99 * (1 + exp Z.re) ≤ ‖1 + Complex.exp Z‖ ∧
    ‖Complex.exp Z / (1 + Complex.exp Z) - rho Z.re‖ ≤ 0.02 * rho Z.re := by
  let s := Complex.exp Z
  let r := exp Z.re
  have hp : 0 < r := exp_pos _
  have he : ‖s-r‖ ≤ 0.01*r := exp_direction hi
  have hh := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re, Complex.ofReal_re] at hh
  have hr : 0.99*(1+r) ≤ (1+s).re := by
    rw [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp hh).1]
  have hu := hr.trans (Complex.re_le_norm _)
  have hn : 1+s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hu)
  refine ⟨Complex.mem_slitPlane_iff.mpr (.inl (lt_of_lt_of_le (by positivity) hr)), hu, ?_⟩
  have hn' : (↑(1+r:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [rho, Complex.ofReal_div, show s/(1+s) - (r:ℂ)/↑(1+r:ℝ) = (s-r) / ((1+s)*↑(1+r:ℝ)) by
    field_simp; push_cast; ring, norm_div, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity : 0 ≤ 1+r),
    ← mul_div_assoc, div_mul_eq_div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (norm_pos_iff.mpr hn)]
  nlinarith

theorem rate_of_close {w : ℂ} {t e : ℝ} (ht : t ≤ 1) (ht' : 0 ≤ t) (he : ‖w-t‖ ≤ e) :
    Rates w (t-e) (t+e) := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) t w
  have h₂ := norm_le_norm_sub_add w (t:ℂ)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr ht),
    Complex.ofReal_one, norm_sub_rev (t:ℂ)] at h₁
  rw [Complex.norm_real, norm_of_nonneg ht'] at h₂
  exact ⟨by linarith, by linarith⟩

namespace Trial

def west (C : Trial) (Z : ℂ) := -C.h * Complex.exp Z
def lane (C : Trial) (x : Input) (B : ℝ) := rect (x.L - log C.R) (log B - log C.R) 0.005
def weight (C : Trial) (x : Input) (t : ℝ) := (x.d:ℝ) + C.p * rho t

structure Corridor (C : Trial) (x : Input) (B : ℝ) : Prop where
  low : exp x.L ≤ B
  high : B ≤ (C.out x 0 0).B
  sep : ∀ Z ∈ C.lane x B, (C.R + ‖C.west Z‖) / 10 ≤ ‖C.west Z - C.X‖ ∧
    1 - C.west Z / C.X ∈ Complex.slitPlane

variable {C : Trial} {x : Input} {N : ℕ} {Z : ℂ} {B : ℝ} (h : C.Placed x) (hd : Large x.d)
  (hx : x.Legal N) (hc : C.Corridor x B) (hz : Z ∈ C.lane x B)

theorem west_norm (C : Trial) (Z : ℂ) : ‖C.west Z‖ = C.R * exp Z.re := by
  rw [west, norm_mul, norm_neg, Complex.norm_exp]; rfl

include h

theorem Placed.west_ne (Z) : C.west Z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h.nz.1) (Complex.exp_ne_zero _)

theorem Placed.west_log (Z) : log ‖C.west Z‖ = log C.R + Z.re := by
  rw [C.west_norm, log_mul (zero_lt_one.trans h.one).ne' (exp_pos _).ne', log_exp]

theorem Placed.west_inner (hi : |Z.im| ≤ 0.005) :
    ‖C.west Z / (C.west Z - C.h) - rho Z.re‖ ≤ 0.02*rho Z.re := by
  have hn := h.nz.1
  rw [west, show -C.h*Complex.exp Z - C.h = -C.h * (1+Complex.exp Z) by ring,
    mul_div_mul_left _ _ (neg_ne_zero.mpr hn)]
  exact (fraction hi).2.2

theorem Placed.west_range (hb : 0 < B) (hz : Z ∈ C.lane x B) :
    exp x.L ≤ ‖C.west Z‖ ∧ ‖C.west Z‖ ≤ B := by
  have hn := norm_pos_iff.mpr (h.west_ne Z)
  rw [← le_log_iff_exp_le hn, ← log_le_log_iff hn hb, h.west_log]
  constructor <;> linarith [hz.1.1, hz.1.2]

include hc hz in
theorem Corridor.west_outer : ‖C.west Z / (C.west Z - C.X)‖ ≤ 10 * rho Z.re := by
  have hh := (hc.sep Z hz).1
  have hr := zero_lt_one.trans h.one
  have hp : 0 < ‖C.west Z-C.X‖ := by linarith [norm_nonneg (C.west Z)]
  rw [norm_div, C.west_norm, rho, ← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
  rw [C.west_norm] at hh
  linarith [mul_le_mul_of_nonneg_right hh (exp_pos Z.re).le]

include hd hx

theorem Placed.short (ho : C.Output x) : C.Corridor x (4*C.R) := by
  have hr := zero_lt_one.trans h.one
  have hy : exp x.L ≤ C.R := (le_log_iff_exp_le hr).mp
    (by unfold Input.L; linarith [hx.upper, h.r_big hd, h.r_large hd])
  have hf : 100*C.R ≤ ‖C.X‖ := by nlinarith [h.far hd, h.one]
  refine ⟨by linarith, (show 4*C.R ≤ ‖C.X‖ by linarith).trans ho.domain, fun Z hz => ?_⟩
  have hu := (h.west_range (by positivity) hz).2
  have h₁ := norm_sub_norm_le C.X (C.west Z)
  rw [norm_sub_rev] at h₁
  refine ⟨by linarith, (log_near_one (e := 1/2) ?_ le_rfl).1⟩
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.mpr h.nz.2)]
  linarith

end Trial
end Baker
