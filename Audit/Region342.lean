module

public import Audit.Flights342

/-! Estimates uniform in the tail of the product. -/
@[expose] public noncomputable section

open Set Real Metric

namespace Baker.Web

def pack (C : Trial) (v z : ℂ) := C.left.val z * C.right.val z * ((1-z/v)*(1-z/(-v)))

structure Ready (N : ℕ) (x : Input) (C : Trial) (v u t : ℂ) : Prop where
  legal : x.Legal N
  hd : Large x.d
  hc : C.Placed x
  turn : C.rot = 1
  ht : ‖t‖ ≤ 2
  adj : Adjustment x C t v u
  hd' : Large (lifted x v u).d
  hc' : C.Placed (lifted x v u)
  ho : C.Output (lifted x v u)

namespace Ready

variable {N : ℕ} {x : Input} {C : Trial} {v u t : ℂ} (A : Ready N x C v u t)
include A

theorem reserve10 : 100000 * (x.d:ℝ)^10 ≤ log C.R := by
  have hp := zero_lt_one.trans_le A.hd.one
  apply le_trans _ A.hc.scale
  rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [A.hd.logLo, A.hd.logSpread (by norm_num : (200000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90), log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000)]

theorem log_cost : 1000*x.L ≤ log C.R :=
  (mul_le_mul_of_nonneg_left A.legal.upper (by norm_num : (0:ℝ) ≤ 1000)).trans
    (A.hc.r_big A.hd)

theorem rotation : (C.out (lifted x v u) 0 0).σ ≤ exp (-2 * log C.R) := by
  have hr := log_pos A.hc.one
  have hp : 0 < (C.p:ℝ) := by linarith [A.hc.p_big A.hd]
  have hb : 2*log C.R ≤ (C.p:ℝ) ^ (0.88:ℝ) := by
    rw [le_rpow_iff_log_le (by positivity) hp,log_mul (by norm_num) hr.ne']
    linarith [A.hc.log_r_small A.hd,(A.hc.log_p A.hd).1,A.hc.r_large A.hd,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply exp_le_exp.mpr
  rw [neg_mul]
  exact neg_le_neg (hb.trans (rpow_le_rpow hp.le (A.hc'.degree_bounds A.hd').1 (by norm_num)))

theorem tail_error : (C.out (lifted x v u) 0 0).δ ≤ exp (-2 * log C.R) := by
  apply (A.hc'.delta A.hd').trans
  have hp := A.hc.x_room A.hd
  linarith [exp_le_exp.mpr (show -20 * (C.p:ℝ) ≤ -2 * log C.R by
    linarith [mul_le_mul_of_nonneg_right A.hd.one (log_pos A.hc.one).le,log_pos A.hc.one])]

theorem packed {z : ℂ} (hz : ‖z‖ ≤ exp (0.65 * log C.R)) :
    ‖pack C v z - 1‖ ≤ exp (-0.08 * log C.R) := by
  have hr := zero_lt_one.trans A.hc.one
  have hh := A.hc.r_large A.hd
  let e := exp (-0.09 * log C.R)
  have he : 0 < e := exp_pos _
  have hs : e ≤ 1/100 := by unfold e; rw [neg_mul]; exact small_exp (by linarith)
  have h1 : C.R ^ (1/4:ℝ) * (‖z‖ / C.R) ≤ e := by
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz hr.le)
      (by positivity : 0 ≤ C.R ^ (1/4:ℝ))).trans
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_rpow hr,
      log_div (exp_pos _).ne' hr.ne',log_exp]
    linarith
  have h2 : (C.m:ℝ) ≤ C.R ^ (1/4:ℝ) := by
    linarith [C.p_bounds.2,C.m_bounds.2,Nat.cast_nonneg (α := ℝ) C.p]
  have h3 : C.p * (‖z‖/C.R) + C.m * (‖z‖/‖C.X‖) ≤ 2*e := by
    have h3a := (mul_le_mul_of_nonneg_right C.p_bounds.2 (div_nonneg (norm_nonneg z) hr.le)).trans h1
    have h3b := (mul_le_mul h2 (div_le_div_of_nonneg_left (norm_nonneg z) hr A.hc.distant)
      (by positivity) (by positivity)).trans h1
    linarith
  have hp : ‖C.left.val z * C.right.val z - 1‖ ≤ 4*e := by
    apply (C.pair_bound z).trans
    have hh' := (abs_le.mp (abs_exp_sub_one_le (show |2*e| ≤ 1 by rw [abs_of_pos (by positivity)]; linarith))).2
    rw [abs_of_pos (by positivity : 0 < 2*e)] at hh'
    linarith [exp_le_exp.mpr h3]
  have hv : ‖z/v‖ ≤ e := by
    have hpos := norm_pos_iff.mpr A.adj.nonzero
    rw [norm_div]
    apply (div_le_div_of_nonneg_right hz hpos.le).trans
    rw [← log_le_iff_le_exp (by positivity),log_div (exp_pos _).ne' hpos.ne', log_exp]
    linarith [A.adj.lower]
  have hq := near_one (show ‖1-z/v-1‖ ≤ e by simpa using hv)
    (show ‖1-z/(-v)-1‖ ≤ e by simpa using hv) (by linarith)
  refine (near_one hp hq (by linarith)).trans ?_
  apply le_trans _ (exp_margin (by norm_num : (0:ℝ) < 11)
    (by linarith : -0.09 * log C.R + 11 ≤ -0.08 * log C.R))
  change _ ≤ 11*e
  linarith

theorem deriv_model (z : ℂ) :
    C.Q' (lifted x v u) z = x.P' z * pack C v z := by
  rw [Trial.Q',A.turn,A.adj.deriv,pack]; ring

theorem close {g : ℂ → ℂ} {b : ℂ} (hp : C.Perturb (lifted x v u) g b) :
    Close x C g := by
  refine ⟨hp.entire,hp.zero,fun z hz => ?_⟩
  have hr := A.hc.r_large A.hd
  have hs : exp (-0.08*log C.R) ≤ 1/100 := by rw [neg_mul]; exact small_exp (by linarith)
  have hm : exp (-2*log C.R) ≤ exp (-0.08*log C.R) := exp_le_exp.mpr (by linarith)
  have hz' : ‖z‖ ≤ (C.out (lifted x v u) 0 0).B :=
    hz.trans (((le_log_iff_exp_le (zero_lt_one.trans A.hc.one)).mp (by linarith)).trans
      (A.hc.distant.trans A.ho.domain))
  obtain ⟨e,_,he,eq⟩ := hp.err
  have h1 := near_one (hp.rot.trans (A.rotation.trans hm)) (A.packed hz) (by linarith)
  have h2 := near_one h1 (show ‖1+e z-1‖ ≤ exp (-0.08*log C.R) by
    simpa using (he z hz').trans (A.tail_error.trans hm)) (by linarith)
  refine ⟨_,h2.trans ?_,?_⟩
  · linarith [exp_margin (by norm_num : (0:ℝ) < 7)
      (by linarith : -0.08*log C.R + 7 ≤ -0.07*log C.R)]
  rw [eq,A.hc'.derivative,A.deriv_model]; ring

end Ready
end Baker.Web
#print axioms Baker.Web.Ready.close
