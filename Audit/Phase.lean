module

public import Audit.Scales
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The same representative of the initial phase defect is used throughout
the angle interval. In particular it does not depend on β or X. -/

@[expose] public noncomputable section

open Real

namespace Baker

def cis (t : ℝ) := Complex.exp (t * Complex.I)

theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_pow (d : ℕ) (t : ℝ) : (cis t)^d = cis (d*t) := by
  unfold cis; rw [← Complex.exp_natCast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

theorem cis_zero : cis 0 = 1 := by simp [cis]

namespace Input

variable (x : Input)

def model (t : ℝ) : ℕ → ℂ
  | 0 => cis t * x.y
  | i+1 => cis t * x.a * model t i ^ x.d

def S : ℕ → ℝ
  | 0 => 0
  | i+1 => 1 + x.d * S i

def defect (v : ℂ) := Complex.arg (-(v * exp (x.u x.k)) / x.model 0 x.k)

def turn (v : ℂ) (ψ : ℝ) :=
  (x.defect v + ψ / (x.d : ℝ)^x.q) / (x.S (x.k+1) + x.S x.q / (x.d : ℝ)^x.q)

def angle (t ψ : ℝ) (i : ℕ) := (ψ - x.S i * t) / (x.d : ℝ)^i

def W (r : ℝ) := (evenFloor ((exp r) ^ (1/4 : ℝ)) : ℝ) * exp (x.u x.n) / exp r

def φ : ℝ := if 0 < x.q then 0.7 else 0

def ψ (r β : ℝ) := if 1.22 < x.E then x.φ / x.d else
  if 0 < x.q then (x.W r * β + x.φ) / (x.d + x.W r) else 0

def trial (r : ℝ) (v : ℂ) (β : ℝ) (X : ℂ) : Trial :=
  ⟨-(v * exp r) * cis β, X, x.turn v (x.ψ r β)⟩

theorem trial_norm {v : ℂ} (hv : ‖v‖ = 1) (r β : ℝ) (X : ℂ) :
    (x.trial r v β X).R = exp r := by
  simp [Trial.R, trial, hv, cis_norm]

theorem continuous_turn (r : ℝ) (v : ℂ) : Continuous (fun β => x.turn v (x.ψ r β)) := by
  unfold turn ψ; split
  · exact continuous_const
  split <;> fun_prop

theorem geom (i : ℕ) : 0 ≤ x.S i := by
  induction i with
  | zero => simp [S]
  | succ i ih => rw [S]; positivity

theorem S_next (i : ℕ) : x.S (i+1) = x.S i + (x.d : ℝ)^i := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    conv_lhs => rw [S, ih]
    conv_rhs => rw [S, pow_succ]
    ring

theorem S_lower (i : ℕ) : (x.d : ℝ)^i ≤ x.S (i+1) := by
  rw [x.S_next]; exact le_add_of_nonneg_left (x.geom i)

theorem rotation (i : ℕ) (t : ℝ) : x.model t i = x.model 0 i * cis (x.S (i+1) * t) := by
  induction i with
  | zero => simp [model, cis_zero, S, mul_comm]
  | succ i ih =>
    rw [model, model, ih, mul_pow, cis_pow, cis_zero,
      show x.S (i+1+1) = 1 + x.d * x.S (i+1) by rw [S], add_mul, one_mul,
      mul_assoc (x.d : ℝ), cis_add]
    ring_nf

variable {x} {N : ℕ} (hx : x.Legal N)

include hx

theorem radius_succ (i : ℕ) : exp (x.u (i+1)) = ‖x.a‖ * exp (x.u i) ^ x.d := by
  rw [hx.u_succ, exp_add, exp_log (norm_pos_iff.mpr hx.nz), exp_natCast_mul, mul_comm]

theorem model_norm (t : ℝ) (i : ℕ) : ‖x.model t i‖ = exp (x.u i) := by
  induction i with
  | zero =>
    rw [model, norm_mul, cis_norm, one_mul, u_zero, L, exp_log (by linarith [hx.scale, hx.degree])]
  | succ i ih => rw [model, norm_mul, norm_mul, cis_norm, one_mul, norm_pow, ih, radius_succ hx]

theorem model_ne (t : ℝ) (i : ℕ) : x.model t i ≠ 0 :=
  norm_pos_iff.mp (by rw [model_norm hx]; exact exp_pos _)

theorem direction : ∃ v : ℂ, ‖v‖ = 1 ∧ x.a * v ^ x.d = v * ‖x.a‖ := by
  let v := cis (-x.a.arg / (x.d - 1 : ℝ))
  have hp : (x.d : ℝ) - 1 ≠ 0 := by linarith [hx.degree]
  have he : x.a * v ^ (x.d - 1) = (‖x.a‖ : ℂ) := by
    unfold v
    rw [cis_pow, Nat.cast_sub (by have := hx.big; omega), Nat.cast_one, mul_div_cancel₀ _ hp]
    unfold cis
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, ← div_eq_mul_inv,
      div_eq_iff (Complex.exp_ne_zero _), Complex.norm_mul_exp_arg_mul_I]
  have hm := congrArg (fun w => w * v) he
  simp only [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by have := hx.big; omega : 1 ≤ x.d)] at hm
  exact ⟨v, cis_norm _, hm.trans (mul_comm _ _)⟩

omit hx in
private theorem turn_denom (x : Input) : (x.d : ℝ)^x.k ≤ x.S (x.k+1) + x.S x.q / (x.d : ℝ)^x.q := by
  have h := x.geom x.q
  exact (x.S_lower x.k).trans (le_add_of_nonneg_right (by positivity))

theorem turn_small (v : ℂ) {w : ℝ} (hw : |w| ≤ 1) : |x.turn v w| ≤ 5 / (x.d : ℝ)^x.k := by
  have hd : 1 ≤ (x.d : ℝ) := by linarith [hx.degree]
  have hp : 0 < (x.d : ℝ)^x.k := by positivity
  have hl := turn_denom x
  rw [turn, abs_div, abs_of_pos (hp.trans_le hl)]
  refine div_le_div₀ (by norm_num) ?_ hp hl
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : 0 < (x.d:ℝ)^x.q)]
  have hm : |x.defect v| ≤ π := Complex.abs_arg_le_pi _
  linarith [pi_le_four, div_le_self (abs_nonneg w) (one_le_pow₀ hd (n := x.q))]

theorem phase_k {v : ℂ} (hv : ‖v‖ = 1) (w : ℝ) :
    x.model (x.turn v w) x.k = -(v * exp (x.u x.k)) * cis (x.angle (x.turn v w) w x.q) := by
  have hunit : ‖-(v * exp (x.u x.k)) / x.model 0 x.k‖ = 1 := by
    rw [norm_div, norm_neg, norm_mul, hv, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, model_norm hx, div_self (exp_pos _).ne']
  have he : x.model 0 x.k * cis (x.defect v) = -(v * exp (x.u x.k)) := by
    have hh := Complex.norm_mul_exp_arg_mul_I (-(v * exp (x.u x.k)) / x.model 0 x.k)
    rw [hunit, Complex.ofReal_one, one_mul] at hh
    rw [cis, defect, hh, mul_div_cancel₀ _ (model_ne hx _ _)]
  have hd : 0 < (x.d : ℝ) := by linarith [hx.degree]
  have hne := (lt_of_lt_of_le (by positivity) (turn_denom x)).ne'
  have ht : x.S (x.k+1) * x.turn v w = x.defect v + x.angle (x.turn v w) w x.q := by
    have h := mul_div_cancel₀ (x.defect v + w / (x.d : ℝ)^x.q) hne
    change _ * x.turn v w = _ at h
    rw [angle, sub_div, mul_div_right_comm]
    linarith
  rw [rotation, ht, cis_add, ← mul_assoc, he]

theorem phase_after {v : ℂ} (hv : ‖v‖ = 1) (ha : x.a * v ^ x.d = v * ‖x.a‖)
    (w : ℝ) {j : ℕ} (hj : 0 < j) (hle : j ≤ x.q) :
    x.model (x.turn v w) (x.k+j) = v * exp (x.u (x.k+j)) * cis (x.angle (x.turn v w) w (x.q-j)) := by
  let t := x.turn v w
  have hd : 0 < (x.d : ℝ) := by linarith [hx.degree]
  have step (i : ℕ) (hi : i < x.q)
      (hi' : x.model t (x.k+i) ^ x.d =
        (v * exp (x.u (x.k+i)) * cis (x.angle t w (x.q-i))) ^ x.d) :
      x.model t (x.k+(i+1)) = v * exp (x.u (x.k+(i+1))) * cis (x.angle t w (x.q-(i+1))) := by
    have he : t + x.d * x.angle t w (x.q-i) = x.angle t w (x.q-(i+1)) := by
      rw [show x.q - i = x.q - (i+1) + 1 by omega, angle, S_next, pow_succ, angle]
      field_simp; ring
    rw [← Nat.add_assoc, model, hi', mul_pow, mul_pow, cis_pow, radius_succ hx, Complex.ofReal_mul,
      Complex.ofReal_pow, ← he, cis_add, ← mul_assoc v, ← ha]
    ring
  induction j with
  | zero => omega
  | succ j ih =>
    apply step j hle
    rcases Nat.eq_zero_or_pos j with hz | hz
    · subst j
      rw [Nat.add_zero, Nat.sub_zero, show x.model t x.k = _ from phase_k hx hv w,
        neg_mul, hx.even.neg_pow]
    · rw [show x.model t (x.k+j) = _ from ih hz (by omega)]

theorem ψ_small (r : ℝ) {β : ℝ} (hb : |β| ≤ 0.3 / x.d) : |x.ψ r β| ≤ 1 / x.d := by
  have hd : 0 < (x.d : ℝ) := by linarith [hx.degree]
  have hf : |x.φ| ≤ 1 := by unfold φ; split <;> norm_num
  have hw : 0 ≤ x.W r := by unfold W; positivity
  unfold ψ; split
  · rw [abs_div, abs_of_pos hd]; gcongr
  split
  · rw [abs_div, abs_of_pos (by positivity : 0 < x.d + x.W r), div_le_div_iff₀ (by positivity) hd]
    apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) hd.le)
    rw [abs_mul, abs_of_nonneg hw]
    rw [le_div_iff₀ hd] at hb
    linarith [mul_le_mul_of_nonneg_left hb hw, mul_le_mul_of_nonneg_right hf hd.le]
  · rw [abs_zero]; positivity

theorem place {r : ℝ} (hs : x.Scale r) (hd : Large x.d) {v : ℂ} (hv : ‖v‖ = 1)
    {β : ℝ} (hb : |β| ≤ 0.3 / x.d) {X : ℂ} (hX : (exp r)^70 ≤ ‖X‖) :
    (x.trial r v β X).Placed x ∧ x.Scale (log (x.trial r v β X).R) := by
  have hr : log (x.trial r v β X).R = r := by rw [x.trial_norm hv, log_exp]
  refine ⟨⟨by rw [hr]; exact hs.lower hx hd, ?_, ?_⟩, hr.symm ▸ hs⟩
  · rw [x.trial_norm hv]; exact hX
  exact turn_small hx v ((ψ_small hx r hb).trans (div_le_self zero_le_one hd.one))

end Input
end Baker

#print axioms Baker.Input.phase_k
#print axioms Baker.Input.phase_after
