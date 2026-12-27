module

public import Audit.Radius

/-! The phase cost p arg(1+exp Z) at a marked point. Only the last
point in row II needs the cancellation built into ψ. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker.Family

variable {x : Input} {N i : ℕ} (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I)
  (hi : x.k < i) (hj : i ≤ x.n)

include hx hd hi hj

theorem mark_range :
    4*x.d*x.L+9 ≤ (F.trial s).alt ((F.trial s).mark x i) ∧
    (F.trial s).alt ((F.trial s).mark x i) ≤ 0.81*log (F.trial s).R ∧
    (F.trial s).mark x i ∈ (F.trial s).strip x := by
  have h := F.placed hx hd s
  have hs := F.scaled s
  have hr := h.r_large hd
  have hu : x.u i ≤ 0.8*log (F.trial s).R := by
    rcases hj.eq_or_lt with rfl | he
    · exact (hs.base_bounds hx hd).2.1
    linarith [hs.before hx hd he]
  have hl := abs_le.mp (F.mark_alt hx hd s hj)
  have ha := hx.u_high hd hi
  refine ⟨by linarith, by linarith, Trial.strip_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_right hd.one hx.L_pos.le, hx.L_pos]
  · linarith [h.headroom hd (F.output hx hd s), h.logX]
  linarith [F.mark_angle hx hd s hi hj, mul_le_mul_of_nonneg_right hd.big
    (abs_nonneg ((F.trial s).mark x i).im)]

theorem mark_cost :
    (F.trial s).p*exp ((F.trial s).mark x i).re * |((F.trial s).mark x i).im| ≤ 1.1 := by
  let C := F.trial s
  have h := F.placed hx hd s
  have hs := F.scaled s
  by_cases small : x.u i ≤ 0.739*log C.R
  · have hp : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
    have hh : C.p*exp (C.mark x i).re ≤ 1 := by
      rw [← log_le_log_iff (by positivity) zero_lt_one, log_one, log_mul hp.ne' (exp_pos _).ne', log_exp]
      have hu := (abs_le.mp (F.mark_alt hx hd s hj)).2
      rw [Trial.alt] at hu; linarith [(h.log_p hd).2, h.r_large hd]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans
      (by linarith [(F.mark_range hx hd s hi hj).2.2.2])
  have hj' : i = x.n := hj.eq_or_lt.resolve_right (fun hl => small
    (by linarith [hs.before hx hd hl, h.r_large hd]))
  subst i
  have he : x.E ≤ 1.22 := not_lt.mp (fun he => small (hs.first_window hx hd he).1)
  have hq := F.active.resolve_left (not_lt.mpr he)
  have hm := F.mark_phase hx hd s hi le_rfl
  rw [Nat.sub_self, Input.angle, Input.S, zero_mul, sub_zero, pow_zero, div_one] at hm
  have hw := F.scale.W_cost hx hd he hq
  have ht : x.W F.r*|(C.mark x x.n).im| ≤ 1.01 := by
    have hp := (zero_le_one.trans hw.1)
    have hh := abs_sub_le (C.mark x x.n).im (x.ψ F.r (x.β s)-x.β s) 0
    rw [sub_zero, sub_zero] at hh
    linarith [mul_le_mul_of_nonneg_left hh hp, mul_le_mul_of_nonneg_left hm hp,
      (F.scale.angle_cost hx hd he hq (x.β_bound s)).1, hw.2.2, narrow_precise]
  have hu : C.p*exp (C.mark x x.n).re ≤ 1.01*x.W F.r := by
    have hs := (norm_near (Trial.start_tube hx hd h (F.scaled s) le_rfl)).2
    rw [norm_div, Input.model_norm hx, div_le_iff₀ (exp_pos _)] at hs
    have hr : C.R = exp F.r := x.trial_norm F.unit _ _ _
    have ha := C.west_norm (C.mark x x.n)
    rw [Trial.mark, h.unloc (F.start_ne hx hd s (by omega))] at ha
    have hb : exp (C.mark x x.n).re ≤ 1.01*exp (x.u x.n) / exp F.r := by
      rw [le_div_iff₀ (exp_pos _), ← hr, mul_comm, Trial.mark, ← ha]
      exact hs.trans (mul_le_mul_of_nonneg_right (by linarith [Input.Legal.tube_small hd]) (exp_pos _).le)
    apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) C.p)).trans_eq
    rw [Trial.p, hr, Input.W]; ring
  apply (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
  linarith

theorem marked_phase : |((F.trial s).regular x ((F.trial s).Q x) ((F.trial s).mark x i)).im| ≤ 3 := by
  let C := F.trial s
  let Z := C.mark x i
  have h := F.placed hx hd s
  have hz := (F.mark_range hx hd s hi hj).2
  have hc := F.long hx hd s (by unfold Input.n at hj; omega)
  have hu : ‖C.west Z‖ ≤ 4*C.R := by
    apply le_trans _ (show C.R ≤ 4*C.R by linarith [h.one])
    rw [← log_le_log_iff (norm_pos_iff.mpr (h.west_ne _)) (zero_lt_one.trans h.one), h.west_log]
    exact hz.1.trans (by linarith [log_pos h.one])
  have hh := h.minor hd hu
  have ht : C.p * |(shift Z).im| ≤ 1.2 := by
    have hl : rho Z.re ≤ exp Z.re := div_le_self (exp_pos _).le (by linarith [exp_pos Z.re])
    have hp := Nat.cast_nonneg (α := ℝ) C.p
    linarith [mul_le_mul_of_nonneg_left (shift_im hz.2.2) hp, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hp) (abs_nonneg Z.im), F.mark_cost hx hd s hi hj]
  have hd' := F.mark_angle hx hd s hi hj
  have ha := (hc.info h hd hx (h.fits 0 0) hz.2).res.angle
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) C.m), ← abs_mul] at hh
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) C.p), ← abs_mul, shift] at ht
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x.d), ← abs_mul] at hd'
  simp only [Trial.regular, chart, Trial.westPhase, Complex.add_im, Complex.mul_im,
    Complex.natCast_im, Complex.natCast_re, zero_mul, add_zero] at ha ⊢
  rw [abs_le]; constructor <;> linarith [abs_le.mp hd', abs_le.mp ht, abs_le.mp hh, abs_le.mp ha]

end Baker.Family
