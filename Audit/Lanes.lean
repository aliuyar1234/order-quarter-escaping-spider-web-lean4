module

public import Audit.Corridor

/-! Estimates for the normalized primitive along the regular sector. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Trial

def westPhase (C : Trial) (x : Input) (Z : ℂ) := x.d*Z + C.p*Complex.log (1 + Complex.exp Z) +
  C.m*Complex.log (1 - C.west Z / C.X)

def regular (C : Trial) (x : Input) (g : ℂ → ℂ) :=
  chart (fun Z => g (C.west Z) / C.basis x) (C.westPhase x)

variable {C : Trial} {x : Input} {N : ℕ} {Z z a : ℂ} {B : ℝ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (hc : C.Corridor x B) (hz : Z ∈ C.lane x B)

theorem tilt_bound {u v w l m n : ℝ}
    (h₀ : ∀ i, ‖(z-a)/(z-x.roots i) - u‖ ≤ l)
    (h₁ : ‖(z-a)/(z-C.h) - v‖ ≤ m) (h₂ : ‖(z-a)/(z-C.X) - w‖ ≤ n) :
    ‖C.tilt x a z - (↑(↑(x.d-1:ℕ)*u+C.p*v+C.m*w:ℝ):ℂ)‖ ≤
    ↑(x.d-1:ℕ)*l+C.p*m+C.m*n := by
  let f := fun b : ℂ => (z-a)/(z-b)
  have hi : ‖∑ i, (f (x.roots i) - u)‖ ≤ ↑(x.d-1:ℕ)*l := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h₀ i
  rw [Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul] at hi
  change ‖∑ i, f (C.roots x i) - _‖ ≤ _
  rw [C.sum_roots, nsmul_eq_mul, nsmul_eq_mul, Complex.ofReal_add, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_natCast, add_sub_add_comm, add_sub_add_comm,
    ← mul_sub, ← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hi ?_)) ?_)
  · rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)

include h hd hx

omit h in
theorem old_ratio (hl : exp x.L ≤ ‖z‖) (i : Fin (x.d-1)) :
    ‖z/(z-x.roots i) - 1‖ ≤ 0.001 := by
  have h1 : exp (x.L/10) ≤ 1e-5 * exp x.L := by
    rw [← div_le_iff₀ (exp_pos _), ← exp_sub]
    apply le_trans _ (by linarith [narrow_precise] : narrow/1000 ≤ 1e-5)
    rw [← neg_sub]; exact below_narrow (by linarith [hx.L_ge, hd.trillion])
  have h2 : ‖x.roots i‖ ≤ 1e-5 * ‖z‖ := by linarith [show ‖x.roots i‖ ≤ exp (x.L/10) from hx.old i]
  have h3 := norm_sub_norm_le z (x.roots i)
  have hn : 0 < ‖z-x.roots i‖ := by linarith [exp_pos x.L]
  rw [div_sub_one (norm_pos_iff.mp hn), sub_sub_cancel, norm_div, div_le_iff₀ hn]
  linarith [norm_nonneg z]

include hc hz

theorem Corridor.deriv_scale :
    ‖C.Q' x (C.west Z) * (C.west Z-0) / (C.basis x * Complex.exp (C.westPhase x Z)) - 1‖ ≤ 0.001 := by
  let z := C.west Z
  have hn := h.west_ne Z
  have hi : (↑(x.d-1:ℕ):ℝ)*(exp (x.L/10)/‖z‖) ≤ narrow/1000 := by
    have hb := (h.west_range ((exp_pos _).trans_le hc.low) hz).1
    exact (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le x.d 1))
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hb) (by positivity) (by positivity)).trans
      (hx.old_cost hd)
  have herr := root_error x.roots hn (exp_pos (x.L/10)).le hx.old hi (by linarith [narrow_small])
  have h₁ : 1+Complex.exp Z = 1-z/C.h := by
    unfold z west; rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h.nz.1, sub_neg_eq_add]
  have hm := Complex.slitPlane_ne_zero (fraction hz.2).1
  have hp := Complex.slitPlane_ne_zero (hc.sep _ hz).2
  have hv : C.rot ≠ 0 := Complex.exp_ne_zero _
  have ha := hx.nz
  have hd' : 1 ≤ x.d := by have := hx.big; omega
  have hd₀ : (x.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : C.h^x.d * Complex.exp Z^x.d = z^x.d := by
    unfold z west; rw [mul_pow, hx.even.neg_pow]
  have eq : C.basis x * Complex.exp (C.westPhase x Z) =
      C.rot * (x.d:ℂ) * x.a * (z^(x.d-1)*z) * (C.left.val z * C.right.val z) := by
    rw [basis, westPhase, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul,
      Complex.exp_natCast_mul, Complex.exp_natCast_mul, Complex.exp_log hm, Complex.exp_log hp,
      h₁, ← pow_succ, Nat.sub_add_cancel hd', ← he, left, right, Factor.val, Factor.val]
    unfold z; ring
  rw [h₁] at hm
  rw [eq]
  apply le_trans _ (herr.trans (by linarith [narrow_precise]))
  apply le_of_eq
  change ‖C.Q' x z * (z-0) / _ - 1‖ = _
  rw [sub_zero, Q', Input.P', left, right, Factor.val, Factor.val]
  congr 2; unfold z at hm ⊢; field_simp

theorem Corridor.field : C.Field x 0 (C.west Z) (C.basis x * Complex.exp (C.westPhase x Z))
    (C.weight x Z.re) := by
  let t := rho Z.re
  have ht : 0 < t := (rho_range _).1
  have ht' : t ≤ 1 := (rho_range _).2
  have hb := h.west_range ((exp_pos _).trans_le hc.low) hz
  have h₁ (i : Fin (x.d-1)) : ‖(C.west Z-0)/(C.west Z-x.roots i)-(↑(1:ℝ):ℂ)‖ ≤ 0.001 := by
    rw [sub_zero, Complex.ofReal_one]; exact old_ratio hd hx hb.1 i
  have h₂ : ‖(C.west Z-0)/(C.west Z-C.h)-t‖ ≤ 0.02*t := by
    rw [sub_zero]; exact h.west_inner hz.2
  have h₃ : ‖(C.west Z-0)/(C.west Z-C.X)‖ ≤ 10*t := by
    rw [sub_zero]; exact hc.west_outer h hz
  have h₄ : (↑(x.d-1:ℕ):ℝ) = (x.d:ℝ)-1 := by rw [Nat.cast_sub (by have := hx.big; omega), Nat.cast_one]
  have h₅ : 0 ≤ (C.p:ℝ)*t := by positivity
  have h₆ := mul_le_mul_of_nonneg_right C.m_bounds.2 ht.le
  have h₇ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le ht') (Nat.cast_nonneg (α := ℝ) C.p)
  have h₈ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le ht') (Nat.cast_nonneg (α := ℝ) C.m)
  have h₉ : 1e11 ≤ C.weight x Z.re := by change _ ≤ (x.d:ℝ) + C.p*t; linarith [hd.trillion]
  refine ⟨h₉, by rw [norm_zero]; exact ((exp_pos _).le.trans hc.low).trans hc.high,
    hb.2.trans hc.high, ?_, ?_, hc.deriv_scale h hd hx hz⟩
  · apply good_groups (by linarith) (fun i => rate_of_close le_rfl zero_le_one (h₁ i))
      (rate_of_close ht' ht.le h₂) (rates_abs h₃) <;> rw [h₄] <;> unfold weight <;>
      dsimp [t] at * <;> linarith [hd.trillion]
  have hm := tilt_bound h₁ h₂ (w := 0) (n := 10*t) (by rw [Complex.ofReal_zero, sub_zero]; exact h₃)
  rw [h₄, mul_one, mul_zero, add_zero, sub_add_eq_add_sub, Complex.ofReal_sub, Complex.ofReal_one] at hm
  change ‖C.tilt _ _ _ - (↑(C.weight x Z.re) - 1)‖ ≤ _ at hm
  rw [show C.tilt x 0 (C.west Z) - ↑(C.weight x Z.re) =
    (C.tilt x 0 (C.west Z) - (↑(C.weight x Z.re)-1)) - 1 by ring]
  apply (norm_sub_le _ _).trans; rw [norm_one]
  change _ ≤ 0.03*((x.d:ℝ) + C.p*t)
  linarith [hd.trillion]

end Baker.Trial
