module

public import Audit.Beta

/-! Size of the model critical value V₀. Unlike Q(h) it is independent
of X, so it can be used for the terminal placement X = V₀. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

theorem Large.enormous {d : ℝ} (hd : Large d) : 1000000000000 ≤ d ^ (0.02 : ℝ) := by
  rw [show (0.02:ℝ) = 0.01 + 0.01 by norm_num, rpow_add (zero_lt_one.trans_le hd.one)]
  nlinarith [hd.gap]

theorem Large.trillion {d : ℝ} (hd : Large d) : 1000000000000 ≤ d :=
  hd.enormous.trans (rpow_le_self_of_one_le hd.one (by norm_num))

theorem below_narrow {s : ℝ} (hs : 100001000 ≤ s) : exp (-s) ≤ narrow / 1000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm]
  exact exp_margin (by norm_num) (by linarith)

namespace Trial

variable (C : Trial) (x : Input)

def basis := C.rot * (x.d : ℂ) * x.a * C.h^x.d
def V₀ := C.basis x * mass (x.d-1) C.p 1
def profile (g : ℂ → ℂ) (v : ℂ) := g (C.h * v) / C.basis x
def offsets (i : Fin (x.d-1)) := x.roots i / C.h

namespace Placed

variable {C x} {N : ℕ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)

include h hd

theorem r_d : 1000 * (x.d:ℝ) ≤ log C.R :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0)) (by norm_num)).trans (h.r_big hd)

theorem log_p : 1/4 * log C.R - 1 ≤ log C.p ∧ log C.p ≤ 1/4 * log C.R := by
  have hp : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
  have hr := zero_lt_one.trans h.one
  have h1 := log_le_log (rpow_pos_of_pos hr _) (h.spike hd)
  have h2 := log_le_log hp C.p_bounds.2
  rw [log_rpow hr, log_mul (by norm_num) hp.ne'] at h1
  rw [log_rpow hr] at h2
  exact ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)], h2⟩

theorem mass_pos : 0 < mass (x.d-1) C.p 1 := by
  have hp : 1 ≤ (C.p:ℝ) := by linarith [h.p_big hd]
  exact lt_of_lt_of_le (by positivity) (mass_lower _ hp)

theorem log_mass : -0.2501 * x.d * log C.R ≤ log (mass (x.d-1) C.p 1) ∧
    log (mass (x.d-1) C.p 1) ≤ -0.2499 * x.d * log C.R := by
  have hp : 1 ≤ (C.p:ℝ) := by linarith [h.p_big hd]
  have hp' := zero_lt_one.trans_le hp
  have h1 : 1 ≤ x.d := by exact_mod_cast hd.one
  have he : ((x.d - 1 : ℕ):ℝ) = (x.d:ℝ)-1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have h2 : 0 < ((x.d-1 : ℕ):ℝ) := by rw [he]; linarith [hd.big]
  have hr := h.r_large hd
  have h3 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) x.d)
  constructor
  · have hl := log_le_log (by positivity) (mass_lower (x.d-1) hp)
    rw [Nat.sub_add_cancel h1, log_div (by positivity) (by norm_num), log_pow,
      log_div one_ne_zero (by positivity), log_one, log_mul (by norm_num) hp'.ne'] at hl
    linarith [hd.one, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
        (Nat.cast_nonneg (α := ℝ) x.d),
      mul_le_mul_of_nonneg_left (h.log_p hd).2 (Nat.cast_nonneg (α := ℝ) x.d)]
  have hu := log_le_log (h.mass_pos hd) (mass_upper h2 hp')
  rw [log_pow, log_div h2.ne' hp'.ne'] at hu
  have h4 := mul_le_mul_of_nonneg_left (h.log_p hd).1 h2.le
  have h5 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h2) h2.le
  rw [he] at hu h4 h5
  linarith [h.r_big hd, mul_le_mul_of_nonneg_right hd.big (log_pos h.one).le, hd.big]

include hx

theorem basis_ne : C.basis x ≠ 0 := by
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  have hp : (x.d:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hd.one).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr hp) hx.nz) (pow_ne_zero _ h.nz.1)

theorem V₀_ne : C.V₀ x ≠ 0 := mul_ne_zero (h.basis_ne hd hx)
  (Complex.ofReal_ne_zero.mpr (h.mass_pos hd).ne')

theorem V₀_size : 0.7498 * x.d * log C.R ≤ log ‖C.V₀ x‖ ∧
    log ‖C.V₀ x‖ ≤ 0.7502 * x.d * log C.R := by
  have hr := zero_lt_one.trans h.one
  have hp := zero_lt_one.trans_le hd.one
  have ha := norm_pos_iff.mpr hx.nz
  have hm := h.mass_pos hd
  rw [V₀, norm_mul, Complex.norm_real, norm_of_nonneg hm.le,
    log_mul (norm_pos_iff.mpr (h.basis_ne hd hx)).ne' hm.ne', basis,
    norm_mul, norm_mul, norm_mul, C.unit, one_mul, Complex.norm_natCast,
    norm_pow, ← show C.R = ‖C.h‖ from rfl, log_mul (by positivity) (by positivity),
    log_mul hp.ne' ha.ne', log_pow]
  obtain ⟨hl, hu⟩ := h.log_mass hd
  constructor <;> linarith [hd.logLo, log_le_sub_one_of_pos hp, (abs_le.mp hx.lead).1,
    (abs_le.mp hx.lead).2, h.r_big hd, hx.upper, h.r_d hd,
    mul_le_mul_of_nonneg_right hd.big (log_pos h.one).le]

end Placed
end Trial
end Baker

#print axioms Baker.Trial.Placed.V₀_size
