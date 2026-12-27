module

public import Audit.Trek

/-! A path from increment zero to the requested radius necessarily
straddles the critical level after the outward and regular lifts. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker.Family

variable {x : Input} {N j : ℕ} {Z b v : ℂ} {g : ℂ → ℂ}
  (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I) (hp : (F.trial s).Perturb x g b)

include hx hd hp

theorem trail_forward (hj : j ≤ x.q) (hz : (F.trial s).Trail x g v j Z) :
    g^[j+1] ((F.trial s).west Z) = g (F.trial s).X + (F.trial s).Y x*v ∧
    log ‖g (F.trial s).X + (F.trial s).Y x*v‖ + 6 ≤ ((F.trial s).D x:ℝ)^(j+1)*((F.trial s).alt Z+6) := by
  let C := F.trial s
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  induction j generalizing Z with
  | _ =>
    have ha := F.trail_admissible hx hd s hp hj hz
    have ht : x.L ≤ log ‖C.west Z‖ := by
      rw [h.west_log]
      have hb := ha.1
      rw [Trial.alt] at hb; linarith [mul_le_mul_of_nonneg_right hd.one hx.L_pos.le, hx.L_pos]
    have hu : ‖C.west Z‖ ≤ C.roof x := by
      rw [← log_le_log_iff (norm_pos_iff.mpr (h.west_ne _)) ho.pos, h.west_log]; exact ha.2.1.le
    have hh := hp.crude h hd hx ht (h.west_ne _) hu
    rw [h.west_log] at hh
    first
    | have he := (Trial.Trail.first h hd hx ho hp hz).1
      rw [he] at hh
      exact ⟨he, by simpa only [zero_add, pow_one, Trial.alt] using hh⟩
    | rename_i i ih
      obtain ⟨W, hw, hv⟩ := hz
      have he := hw.apply h hd hx hp (F.long hx hd s (by omega))
      obtain ⟨h₁, h₂⟩ := ih (by omega) hv
      rw [he, h.west_log] at hh
      rw [Function.iterate_succ_apply, he, h₁, pow_succ _ (i+1), mul_assoc]
      exact ⟨rfl, h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩

theorem bottom_rise : (F.trial s).alt ((F.trial s).rise x g) = log ‖g (F.trial s).h‖ ∧
    |((F.trial s).rise x g).im - (0.6*(s:ℝ)-0.3)| ≤ 0.003 := by
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  refine ⟨(hp.rise h hd hx ho).2, ?_⟩
  rw [Trial.rise, Complex.sub_im, abs_le]
  constructor <;> linarith [abs_le.mp (F.pole_angle hx hd s).1, abs_le.mp (hp.summit h hd hx ho).1]

theorem bottom_box (hz : (F.trial s).Trail x g v x.q Z) (hr : (Z-(F.trial s).rise x g).re ≤ 0) :
    Z-(F.trial s).rise x g ∈ x.box (g (F.trial s).h) := by
  obtain ⟨he, hi⟩ := F.bottom_rise hx hd s hp
  have ha := (F.trail_admissible hx hd s hp le_rfl hz).1
  rw [Trial.alt] at he ha
  refine ⟨by rw [Complex.sub_re]; linarith, hr.trans_lt (log_pos one_lt_two), ?_⟩
  rw [Complex.sub_im, abs_lt]
  constructor <;> linarith [abs_le.mp hi, abs_le.mp (F.bottom_angle hx hd s hz), s.property.1, s.property.2]

theorem bottom_left (hz : (F.trial s).Trail x g 0 x.q Z) : (Z-(F.trial s).rise x g).re < 0 := by
  have h := F.placed hx hd s
  have hv := (hp.critical_log h hd hx (F.output hx hd s)).2.1
  have hr := (F.bottom_rise hx hd s hp).1
  have ht := h.r_large hd
  rw [F.logR] at ht hv
  have hu := mul_le_mul_of_nonneg_right hd.big (by linarith : 0 ≤ F.r)
  rw [Trial.alt, F.logR] at hr
  rw [Complex.sub_re]
  by_cases hq : x.q = 0
  · have he := F.active.resolve_right (by omega)
    rw [hq] at hz
    rw [hz.origin, h.loc_re h.nz.2, F.logR]; linarith [F.X_high hx hd s he]
  have hh := (Complex.abs_re_le_norm _).trans (F.trail_start hx hd s hp le_rfl hz)
  have ha := (F.mark_range hx hd s (by unfold Input.n; omega)
    (show x.n+1-x.q ≤ x.n by omega)).2.1
  rw [Complex.sub_re] at hh
  rw [Trial.alt, F.logR] at ha
  linarith [abs_le.mp hh, Input.Legal.eps_tube hd, Input.Legal.tube_small hd]

theorem bottom_right (hz : (F.trial s).Trail x g v x.q Z)
    (he : (F.trial s).endlog x ≤ log ‖g (F.trial s).X+(F.trial s).Y x*v‖) :
    0 < (Z-(F.trial s).rise x g).re := by
  have hh := (F.trail_forward hx hd s hp le_rfl hz).2
  have hl : 0.751*x.d*F.r + 6 < (F.trial s).alt Z + 6 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((F.trial s).D x:ℝ)^(x.q+1))
    linarith [F.length hx hd s]
  have hr := (F.bottom_rise hx hd s hp).1
  have hv := (hp.critical_log (F.placed hx hd s) hd hx (F.output hx hd s)).2.2
  rw [F.logR] at hv
  rw [Trial.alt] at hl hr; rw [Complex.sub_re]; linarith

end Baker.Family
