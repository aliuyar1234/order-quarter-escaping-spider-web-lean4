module

public import Audit.Region342

/-! The first critical point sends the incoming disk within 1/R of t. -/
@[expose] public noncomputable section

open Set Real Metric

namespace Baker.Web

theorem poly_bound {x : Input} {r : ℝ} (hd : Large x.d)
    (hr : 1000 * (x.d:ℝ) ≤ log r) (ha : x.a ≠ 0) (hl : log ‖x.a‖ ≤ 3 * log r)
    (hb : ∀ i, ‖x.roots i‖ ≤ r) {z : ℂ} (hz : ‖z‖ ≤ 2*r) :
    ‖x.P' z‖ ≤ exp (10*x.d*log r) := by
  have hr0 : 0 < r := by
    have hr' : r ≠ 0 := by intro he; rw [he,log_zero] at hr; linarith [hd.one]
    exact lt_of_le_of_ne (by linarith [hz,norm_nonneg z]) hr'.symm
  have hh : 1 ≤ 3*r := by linarith [hd.one,log_le_sub_one_of_pos hr0]
  have h1 := (prod_bound x.roots z hb).trans ((pow_le_pow_left₀ (by positivity)
    (by linarith : ‖z‖+r ≤ 3*r) (x.d-1)).trans (pow_le_pow_right₀ hh (Nat.sub_le x.d 1)))
  rw [Input.P',norm_mul,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (x.d:ℝ)*‖x.a‖)).trans
  have hp := zero_lt_one.trans_le hd.one
  have hn := norm_pos_iff.mpr ha
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul hp.ne' hn.ne',log_pow,log_mul (by norm_num) hr0.ne']
  linarith [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hd.one
    (by linarith [hd.one] : 0 ≤ log r),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)) hp.le]

namespace Ready

variable {N : ℕ} {x : Input} {C : Trial} {v u t : ℂ} (A : Ready N x C v u t)
  {g : ℂ → ℂ} {b : ℂ} (hp : C.Perturb (lifted x v u) g b)
include A

theorem side {z : ℂ} (hz : ‖z‖ ≤ 2*C.R) :
    ‖(lifted x v u).P' z‖ * ‖C.right.val z‖ ≤ exp (0.01*C.p) := by
  have hs := poly_bound A.hd' (A.hc'.r_d A.hd') A.adj.wide.nz (abs_le.mp A.adj.wide.lead).2
    A.adj.wide.old hz
  have hh := A.hc.outer_factor A.hd (z := z) (by linarith [A.hc.one])
  have ht := norm_sub_norm_le (C.right.val z) 1
  rw [norm_one] at ht
  have hh' : ‖C.right.val z‖ ≤ 2 := by linarith [narrow_small]
  apply (mul_le_mul hs hh' (norm_nonneg _) (exp_pos _).le).trans
  rw [mul_comm]
  exact exp_margin (by norm_num) (by linarith [A.hc'.x_room A.hd',A.hc.p_big A.hd])

theorem scaled {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 2*C.R) (hv : ‖1-z/C.h‖ ≤ 1+a) :
    ‖C.Q' (lifted x v u) z‖ ≤ exp ((0.01+a)*C.p) := by
  rw [Trial.Q',norm_mul,norm_mul,C.unit,one_mul,norm_mul,mul_left_comm]
  have hs := A.side hz
  have he : ‖C.left.val z‖ ≤ exp (C.p*a) := by
    change ‖(1-z/C.h)^C.p‖ ≤ _
    rw [norm_pow]; exact pow_exp (norm_nonneg _) hv _
  apply (mul_le_mul he hs (by positivity) (exp_pos _).le).trans
  rw [← exp_add]; exact le_of_eq (by ring_nf)

include hp

theorem center : ‖g C.h - b*t‖ ≤ exp (-2*log C.R) := by
  let Q := C.Q (lifted x v u)
  have hQ := C.polynomial (lifted x v u)
  let F := fun z => g z - b*Q z
  have hF (z : ℂ) : HasDerivAt F (deriv g z - b * deriv Q z) z :=
    (hp.entire z).hasDerivAt.sub ((hQ.1 z).hasDerivAt.const_mul b)
  have h0 : F 0 = 0 := by simp [F,Q,hp.zero,hQ.2.1]
  have hb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) C.R) :
      ‖deriv F z‖ ≤ exp (-3 * log C.R) := by
    rw [mem_closedBall,dist_zero_right] at hz
    obtain ⟨e,_,he,eq⟩ := hp.err
    have hh := (he z (hz.trans (A.hc.distant.trans A.ho.domain))).trans (A.hc'.delta A.hd')
    have hr := zero_lt_one.trans A.hc.one
    have ha : ‖1-z/C.h‖ ≤ 1 + (1:ℝ) := by
      apply (norm_sub_le _ _).trans
      rw [norm_one,norm_div]
      exact add_le_add_right ((div_le_iff₀ hr).mpr (by rwa [one_mul])) _
    have hq := A.scaled (by linarith : ‖z‖ ≤ 2*C.R) ha
    rw [(hF z).deriv,eq,A.hc'.derivative,show deriv Q = _ from hQ.2.2,
      mul_one_add,add_sub_cancel_left,norm_mul,norm_mul,hp.unit,one_mul]
    apply (mul_le_mul hq hh (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith [A.hc.x_room A.hd,mul_le_mul_of_nonneg_right A.hd.one (log_pos A.hc.one).le,
      log_pos A.hc.one]
  have hr := zero_lt_one.trans A.hc.one
  have hh := (convex_closedBall (0:ℂ) C.R).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hF z).differentiableAt) hb (mem_closedBall_self hr.le)
    (show C.h ∈ closedBall (0:ℂ) C.R by rw [mem_closedBall,dist_zero_right]; exact le_rfl)
  rw [h0,sub_zero,sub_zero,show F C.h = g C.h - b*t by unfold F Q; rw [A.adj.value]] at hh
  refine hh.trans (le_of_eq ?_)
  rw [show ‖C.h‖ = exp (log C.R) from (exp_log hr).symm,← exp_add]; ring_nf

theorem flat {z : ℂ} (hz : ‖z/C.h-1‖ ≤ narrow) :
    ‖g z - t‖ ≤ exp (-log C.R) := by
  have hr := zero_lt_one.trans A.hc.one
  rw [div_sub_one A.hc.nz.1,norm_div,← show C.R = ‖C.h‖ from rfl,div_le_iff₀ hr] at hz
  have hm : narrow * C.R ≤ C.R := by nlinarith [narrow_small]
  have hb (w : ℂ) (hw : w ∈ closedBall C.h (narrow*C.R)) :
      ‖deriv g w‖ ≤ exp (-3*log C.R) := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have hh : ‖w‖ ≤ 2*C.R := by
      have hh := norm_sub_norm_le w C.h
      change ‖w‖ - C.R ≤ _ at hh
      linarith
    have he : ‖1-w/C.h‖ ≤ 1+(-0.9:ℝ) := by
      rw [norm_sub_rev,div_sub_one A.hc.nz.1,norm_div,← show C.R = ‖C.h‖ from rfl,div_le_iff₀ hr]
      exact hw.trans (mul_le_mul_of_nonneg_right (by linarith [narrow_small]) hr.le)
    obtain ⟨e,_,he',eq⟩ := hp.err
    have hdom : ‖w‖ ≤ (C.out (lifted x v u) 0 0).B :=
      hh.trans ((mul_le_mul_of_nonneg_left A.hc.distant (by norm_num : (0:ℝ) ≤ 2)).trans
        ((A.hc'.X_Y A.hd' A.ho).trans A.ho.B_large))
    have hu : ‖1+e w‖ ≤ 2 := by
      have ht := (he' w hdom).trans A.tail_error
      have := norm_add_le (1:ℂ) (e w); rw [norm_one] at this
      linarith [exp_le_one_iff.mpr (by linarith [log_pos A.hc.one] : -2 * log C.R ≤ 0)]
    rw [eq,A.hc'.derivative,norm_mul,norm_mul,hp.unit,one_mul]
    apply (mul_le_mul (A.scaled hh he) hu (norm_nonneg _) (exp_pos _).le).trans
    rw [mul_comm]
    apply exp_margin (by norm_num)
    linarith [A.hc.x_room A.hd, mul_le_mul_of_nonneg_right A.hd.one (log_pos A.hc.one).le, A.hc.r_large A.hd]
  have hh := (convex_closedBall C.h (narrow*C.R)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hp.entire z) hb (mem_closedBall_self (mul_nonneg narrow_pos.le hr.le))
    (show z ∈ closedBall C.h (narrow*C.R) by rwa [mem_closedBall,dist_eq_norm])
  have h1 : ‖g z - g C.h‖ ≤ exp (-2*log C.R) := by
    refine hh.trans ((mul_le_mul_of_nonneg_left (hz.trans hm) (exp_pos _).le).trans (le_of_eq ?_))
    conv_lhs => rhs; rw [← exp_log hr]
    rw [← exp_add]; ring_nf
  have h2 : ‖b*t-t‖ ≤ exp (-2*log C.R)*2 := by
    rw [← sub_one_mul,norm_mul]
    exact mul_le_mul (hp.rot.trans A.rotation) A.ht (norm_nonneg _) (exp_pos _).le
  have h3 := norm_sub_le (g z - g C.h) (t - g C.h)
  have h4 := norm_sub_le (g C.h - b*t) (t - b*t)
  rw [sub_sub_sub_cancel_right,norm_sub_rev t] at h3 h4
  linarith [A.center hp,exp_margin (by norm_num : (0:ℝ) < 4)
    (by linarith [A.hc.r_large A.hd] : -2*log C.R+4 ≤ -log C.R)]

end Ready
end Baker.Web
#print axioms Baker.Web.Ready.flat
