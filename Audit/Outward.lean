module

public import Audit.Clear

/-! At X the integration starts at the critical point. The m copies of
X contribute exactly m to the tilt, even for arbitrarily small s. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Trial

def east (C : Trial) (Z : ℂ) := C.X * (1+Complex.exp Z)
def eastPhase (C : Trial) (x : Input) (Z : ℂ) :=
  ((C.m+1:ℕ):ℂ)*Z + C.count x * Complex.log (1+Complex.exp Z)
def outward (C : Trial) (x : Input) (g : ℂ → ℂ) :=
  chart (fun Z => (g (C.east Z)-g C.X) / C.K x) (C.eastPhase x)
def charge (C : Trial) (x : Input) (t : ℝ) := (C.count x:ℝ) * rho t + C.m

variable {C : Trial} {x : Input} {N : ℕ} {Z : ℂ} (h : C.Placed x) (hd : Large x.d)
  (hx : x.Legal N) (hi : |Z.im| ≤ 0.005)

include h hd

theorem Placed.m_large : 1e11 ≤ (C.m:ℝ) := by linarith [h.d_p hd, h.m_p hd, hd.trillion]

theorem Placed.dust : (C.count x:ℝ) * (C.R / ‖C.X‖) ≤ 1e-5 := by
  rw [← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr h.nz.2)]
  nlinarith [h.far hd, h.one, (h.count_bounds hd).2, h.p_le]

include hi

theorem Placed.east_ratio {u : ℂ} (hu : ‖u‖ ≤ C.R) :
    ‖(C.east Z-C.X)/(C.east Z-u) - rho Z.re‖ ≤ 0.025*rho Z.re := by
  let s := Complex.exp Z
  let v := u/C.X
  have hv : ‖v‖ ≤ 0.001 := by
    rw [show v = _ from rfl, norm_div]; exact (div_le_div_of_nonneg_right hu (norm_nonneg _)).trans (h.tiny hd).1
  have he : ‖s‖ = exp Z.re := Complex.norm_exp _
  have hl : 0.99*(1+exp Z.re) ≤ ‖1+s‖ := (fraction hi).2.1
  have hl' : 0.98 ≤ ‖1+s-v‖ := by linarith [norm_sub_norm_le (1+s) v, exp_pos Z.re]
  have hn := norm_pos_iff.mp (show 0 < ‖1+s-v‖ by linarith)
  have hx' := h.nz.2
  have heq : (C.east Z-C.X)/(C.east Z-u) = s / (1+s-v) := by
    rw [east, mul_one_add, add_sub_cancel_left, show C.X+C.X*Complex.exp Z-u = C.X*(1+s-v) by
      unfold v s; field_simp, mul_div_mul_left _ _ hx']
  rw [heq]
  have h1 : ‖s/(1+s)‖ ≤ 2 * rho Z.re := by
    rw [norm_div, he, rho, ← mul_div_assoc, div_le_div_iff₀ (by linarith [exp_pos Z.re]) (by positivity)]
    nlinarith [exp_pos Z.re]
  have h2 : ‖v/(1+s-v)‖ ≤ 0.002 := by rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]; linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s/(1+s)) _).trans ?_
  have hn' := Complex.slitPlane_ne_zero (fraction hi).1
  change 1+s ≠ 0 at hn'
  rw [show s/(1+s-v)-s/(1+s) = s/(1+s)*(v/(1+s-v)) by field_simp; ring, norm_mul]
  exact (add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by have := (rho_range Z.re).1; positivity))
    (fraction hi).2.2).trans (by linarith [(rho_range Z.re).1])

include hx

theorem Placed.east_scale :
    ‖C.Q' x (C.east Z) * (C.east Z-C.X) / (C.K x * Complex.exp (C.eastPhase x Z)) - 1‖ ≤ 0.001 := by
  let s := Complex.exp Z
  have he := h.peak_deriv hd hx (1+s)
  rw [C.rescale_deriv x (C.polynomial x).1, (C.polynomial x).2.2,
    sub_add_cancel_left, (show Even C.m from even_two_mul _).neg_pow] at he
  have hh := Complex.slitPlane_ne_zero (fraction hi).1
  have hs : s ≠ 0 := Complex.exp_ne_zero _
  have hk := h.K_ne hd hx
  have hl : 0.99 ≤ ‖1+s‖ := by
    change _ ≤ ‖1+Complex.exp Z‖; linarith [(fraction hi).2.1, exp_pos Z.re]
  have hcost : (C.count x:ℝ) * (C.R/‖C.X‖ / ‖1+s‖) ≤ 0.0005 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith [h.dust hd]
  have hm := root_error (C.shifts x) hh (div_nonneg (zero_lt_one.trans h.one).le (norm_nonneg _))
    (h.shifts_le hd hx) hcost (by norm_num)
  rw [eastPhase, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul, Complex.exp_log hh]
  have eq : C.Q' x (C.east Z) * (C.east Z-C.X) / (C.K x * (s^(C.m+1) * (1+s)^C.count x)) =
      (∏ i, (1+s-C.shifts x i)) / (1+s)^C.count x := by
    change 1+s ≠ 0 at hh
    rw [show C.east Z-C.X = C.X*s by unfold east s; ring, ← mul_assoc, div_mul_eq_div_div,
      mul_div_right_comm, east, show Complex.exp Z = s by rfl, he, pow_succ]
    field_simp
  rw [eq]; exact hm.trans (by norm_num)

theorem Placed.east_field (ho : C.Output x) (hb : ‖C.east Z‖ ≤ (C.out x 0 0).B) :
    C.Field x C.X (C.east Z) (C.K x * Complex.exp (C.eastPhase x Z)) (C.charge x Z.re) := by
  let t := rho Z.re
  have ht : 0 < t := (rho_range _).1
  have ht' : t ≤ 1 := (rho_range _).2
  have hn : C.east Z-C.X ≠ 0 := by
    rw [east, mul_one_add, add_sub_cancel_left]; exact mul_ne_zero h.nz.2 (Complex.exp_ne_zero _)
  have h₁ (i) := h.east_ratio hd hi ((hx.old i).trans ((le_log_iff_exp_le (zero_lt_one.trans h.one)).mp
    (by linarith [hx.upper, h.r_big hd, h.r_large hd])))
  have h₂ := h.east_ratio hd hi (le_refl C.R : ‖C.h‖ ≤ C.R)
  have h₃ : ‖(C.east Z-C.X)/(C.east Z-C.X)-(↑(1:ℝ):ℂ)‖ ≤ 0 := by simp [div_self hn]
  have he : C.charge x Z.re = ↑(x.d-1:ℕ)*t+C.p*t+C.m := by
    unfold charge count t; rw [Nat.cast_add, add_mul]
  have ht2 := mul_le_of_le_one_right ht.le ht'
  have hp := h.m_large hd
  have hl : 1e11 ≤ C.charge x Z.re := by rw [he]; exact hp.trans (le_add_of_nonneg_left (by positivity))
  refine ⟨hl, ho.domain, hb, ?_, ?_, h.east_scale hd hx hi⟩
  · apply good_groups (by linarith) (fun i => rate_of_close ht' ht.le (h₁ i))
      (rate_of_close ht' ht.le h₂) (rate_of_close le_rfl zero_le_one h₃) <;> rw [he] <;>
      dsimp [t] at * <;> linarith [mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) C.p),
        mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) (x.d-1)),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) C.p) ht.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (x.d-1)) ht.le]
  have hh := tilt_bound h₁ h₂ h₃
  rw [mul_one] at hh
  rw [he]; apply hh.trans; dsimp [t] at *
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C.p) ht.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (x.d-1)) ht.le]

end Baker.Trial
