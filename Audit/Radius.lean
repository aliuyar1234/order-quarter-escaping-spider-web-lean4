module

public import Audit.Length

/-! Locate the marked orbit in the regular chart, without changing the
branch of the logarithm. At the bottom we need the stronger small-disk
estimate, not merely the tube estimate used for the angles. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

def Trial.mark (C : Trial) (x : Input) (i : ℕ) := C.loc (C.start x i)

variable {x : Input} {N i : ℕ} (hx : x.Legal N) (hd : Large x.d)

include hd hx in
theorem Input.Legal.u_high (hi : x.k < i) : 4*x.d*x.L + 10 ≤ x.u i := by
  have hp := mul_le_mul_of_nonneg_left (hx.u_k hd) (Nat.cast_nonneg (α := ℝ) x.d)
  have h₁ := hx.u_succ x.k
  have h₂ := hx.base_mono (show x.k+1 ≤ i from hi)
  have h₃ := mul_le_mul_of_nonneg_right hd.big hx.L_pos.le
  have ha : -x.L ≤ log ‖x.a‖ := (abs_le.mp hx.lead).1
  linarith [(hx.u_bounds hd (x.k+1)).2, (hx.u_bounds hd i).1,
    hx.L_ge, hd.big]

include hd in
theorem Input.S_bound (i : ℕ) : x.S i ≤ (x.d:ℝ)^i := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    rw [x.S_next, pow_succ]; nlinarith [one_le_pow₀ hd.one (n := i), hd.big]

namespace Family

variable (F : Family x) (s : I)

theorem last_mark : (F.trial s).mark x (x.n+1) = (F.trial s).loc (F.trial s).X :=
  congrArg (F.trial s).loc (F.hit s)

include hx hd

theorem center_error (hi : i ≤ x.n) : ∃ u : ℂ, ‖u‖ ≤ epsilon x.d/10000 ∧
    (F.trial s).start x i = x.model (F.trial s).t i * Complex.exp u := by
  have h := F.placed hx hd s
  obtain ⟨u, hu, he⟩ := ((F.trial s).innerQ x).strip h hx hd (F.scaled s) 0 hi (by simp)
    (by simp; linarith [h.r_large hd])
  refine ⟨u, hu.trans ((hx.errors hd hi).trans (hx.small_log hd (by norm_num : (0.1:ℝ) ≤ 0.30))), ?_⟩
  simpa only [Trial.start, Complex.exp_zero, mul_one, mul_zero, zero_add] using he

theorem start_ne (hi : i ≤ x.n+1) : (F.trial s).start x i ≠ 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [show (F.trial s).start x (x.n+1) = _ from F.hit s]; exact (F.placed hx hd s).nz.2
  obtain ⟨_, _, he⟩ := F.center_error hx hd s (Nat.le_of_lt_succ hi)
  rw [he]; exact mul_ne_zero (Input.model_ne hx _ _) (Complex.exp_ne_zero _)

theorem mark_alt (hi : i ≤ x.n) : |(F.trial s).alt ((F.trial s).mark x i) - x.u i| ≤ 1 := by
  obtain ⟨u, hu, he⟩ := F.center_error hx hd s hi
  have h := F.placed hx hd s
  rw [Trial.alt, Trial.mark, h.loc_re (F.start_ne hx hd s (by omega)), add_sub_cancel, he,
    norm_mul, Input.model_norm hx, Complex.norm_exp, ← exp_add, log_exp, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm u).trans (by linarith [Input.Legal.eps_tube hd, Input.Legal.tube_small hd])

theorem nominal (i : ℕ) :
    x.d*|x.angle (F.trial s).t (x.ψ F.r (x.β s)) i - x.β s| ≤ 1.301 := by
  let C := F.trial s
  let u := x.ψ F.r (x.β s)
  have ht := ((F.placed hx hd s).tiny_turn hd).1
  have hu := Input.ψ_small hx F.r (x.β_bound s)
  have hp := zero_lt_one.trans_le hd.one
  have hb := x.β_bound s
  rw [le_div_iff₀ hp] at hu hb
  have ha : x.d*|x.angle C.t u i| ≤ 1.001 := by
    rw [Input.angle, abs_div, abs_of_pos (pow_pos hp i), ← mul_div_assoc, div_le_iff₀ (pow_pos hp i)]
    have hv := abs_sub u (x.S i*C.t)
    rw [abs_mul, abs_of_nonneg (x.geom i)] at hv
    have hm := mul_le_mul_of_nonneg_left ht (x.geom i)
    linarith [mul_le_mul_of_nonneg_left hv hp.le, Input.S_bound hd i, one_le_pow₀ hd.one (n := i)]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le).trans (by linarith)

theorem mark_phase (hi : x.k < i) (hj : i ≤ x.n) :
    |((F.trial s).mark x i).im - (x.angle (F.trial s).t (x.ψ F.r (x.β s)) (x.n-i)-x.β s)| ≤ 2*tube x.d := by
  let C := F.trial s
  let z := C.start x i
  let A := x.model C.t i
  let a := x.angle C.t (x.ψ F.r (x.β s)) (x.n-i)
  have hn : A ≠ 0 := Input.model_ne hx _ _
  have hz : z ≠ 0 := F.start_ne hx hd s (by omega)
  have hv := norm_pos_iff.mp (show 0 < ‖F.v‖ by rw [F.unit]; norm_num)
  have hr := exp_pos F.r
  have hβ : cis (x.β s) ≠ 0 := Complex.exp_ne_zero _
  have hm : A = F.v * exp (x.u i) * cis a := by
    have hh := Input.phase_after hx F.unit F.axis (x.ψ F.r (x.β s)) (j := i-x.k) (by omega)
      (by unfold Input.n at hj; omega)
    rw [Nat.add_sub_of_le hi.le, show x.q-(i-x.k) = x.n-i by unfold Input.n; omega] at hh
    exact hh
  have he : z / (-C.h) = cis (a-x.β s)*(z/A)*↑(exp (x.u i)/exp F.r) := by
    rw [show C.h = -(F.v * exp F.r)*cis (x.β s) by rfl, neg_mul, neg_neg, cis_sub, Complex.ofReal_div]
    field_simp
    linear_combination hm
  have ht : |(Complex.log (z/A)).im| ≤ 2*tube x.d := (Complex.abs_im_le_norm _).trans
    (log_near_one (Trial.start_tube hx hd (F.placed hx hd s) (F.scaled s) hj)
      (by linarith [Input.Legal.tube_small hd])).2
  have ha : |a-x.β s| ≤ 1.301 := (le_mul_of_one_le_left (abs_nonneg _) hd.one).trans
    (F.nominal hx hd s (x.n-i))
  change |(Complex.log (z/(-C.h))).im - (a-x.β s)| ≤ _
  rw [he, log_polar (by positivity) (div_ne_zero hz hn) ((abs_add_le _ _).trans
    (by linarith [Input.Legal.tube_small hd])), add_sub_cancel_left]; exact ht

theorem mark_angle (hi : x.k < i) (hj : i ≤ x.n) :
    x.d * |((F.trial s).mark x i).im| ≤ 1.31 := by
  have hh := abs_sub_le ((F.trial s).mark x i).im (x.angle (F.trial s).t (x.ψ F.r (x.β s))
    (x.n-i)-x.β s) 0
  simp only [sub_zero] at hh
  have ht := Nat.cast_nonneg (α := ℝ) x.d
  linarith [mul_le_mul_of_nonneg_left hh ht, mul_le_mul_of_nonneg_left (F.mark_phase hx hd s hi hj) ht,
    F.nominal hx hd s (x.n-i), hd.tube_cost, narrow_precise]

end Family
end Baker
