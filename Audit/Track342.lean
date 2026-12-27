module

public import Audit.Flatten342
public import Audit.Seed342

/-! Shadow the P-orbit of t through the bounded visit, then join
the two monomial estimates to obtain a transfer between actual disks. -/
@[expose] public noncomputable section

open Set Real Metric

namespace Baker.Web

structure Trip (x : Input) (t w : ℂ) (j : ℕ) (P : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ P
  zero : P 0 = 0
  deriv : deriv P = x.P'
  limit : j ≤ x.d^3
  bounded : ∀ i ≤ j, ‖P^[i] t‖ ≤ exp (0.60*x.L)
  target : P^[j] t = w
  size : ‖w‖ = exp (0.60*x.L)

namespace Ready

variable {N : ℕ} {x : Input} {C : Trial} {v u t w : ℂ} {g P : ℂ → ℂ} {j : ℕ}
    (A : Ready N x C v u t) (hg : Close x C g) (ht : Trip x t w j P)
include A

def region (x : Input) := exp (1000*(x.d:ℝ)^2)

theorem local_max {z : ℂ} (hz : ‖z‖ ≤ region x) :
    ‖x.P' z‖ ≤ exp (10000*(x.d:ℝ)^3) := by
  have hr : log (region x) = 1000*(x.d:ℝ)^2 := log_exp _
  have hr0 : 0 < region x := exp_pos _
  have h1 : 1000*(x.d:ℝ) ≤ log (region x) := by rw [hr]; nlinarith [A.hd.one]
  have h2 : log ‖x.a‖ ≤ 3 * log (region x) := by
    rw [hr]; linarith [(abs_le.mp A.legal.lead).2,A.legal.upper,A.legal.lower,A.legal.degree]
  have h3 (i : Fin (x.d-1)) : ‖x.roots i‖ ≤ region x := by
    exact (A.legal.old i).trans (exp_le_exp.mpr (by linarith [A.legal.upper,A.legal.lower,A.legal.degree]))
  refine (poly_bound A.hd h1 A.legal.nz h2 h3 (by linarith : ‖z‖ ≤ 2*region x)).trans ?_
  rw [hr]; exact le_of_eq (by ring_nf)

theorem slack : 100000 * (x.d:ℝ)^7 ≤ log C.R :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ A.hd.one (by norm_num : (7:ℕ) ≤ 10))
    (by norm_num : (0:ℝ) ≤ 100000)).trans A.reserve10

include hg ht

theorem local_error {z : ℂ} (hz : ‖z‖ ≤ region x) :
    ‖g z - P z‖ ≤ exp (-0.05*log C.R) := by
  let F := fun w => g w - P w
  have hF (w : ℂ) : HasDerivAt F (deriv g w - deriv P w) w :=
    (hg.entire w).hasDerivAt.sub (ht.entire w).hasDerivAt
  have hs := pow_le_pow_right₀ A.hd.one (by norm_num : (2:ℕ) ≤ 7)
  have hc : 10000*(x.d:ℝ)^3 ≤ 0.01 * log C.R := by
    have hh := pow_le_pow_right₀ A.hd.one (by norm_num : (4:ℕ) ≤ 7)
    rw [pow_succ] at hh
    linarith [A.slack,mul_le_mul_of_nonneg_left A.hd.big
      (by positivity : 0 ≤ (x.d:ℝ)^3),one_le_pow₀ A.hd.one (n:=3)]
  have he (w : ℂ) (hw : w ∈ closedBall (0:ℂ) (region x)) :
      ‖deriv F w‖ ≤ exp (-0.06*log C.R) := by
    rw [mem_closedBall,dist_zero_right] at hw
    obtain ⟨q,hq,eq⟩ := hg.err w (hw.trans (exp_le_exp.mpr
      (by linarith [A.slack,A.hc.r_large A.hd] : 1000*(x.d:ℝ)^2 ≤ 0.65*log C.R)))
    rw [(hF w).deriv,eq,ht.deriv,← mul_sub_one,norm_mul]
    apply (mul_le_mul (A.local_max hw) hq (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  have hh := (convex_closedBall (0:ℂ) (region x)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hF z).differentiableAt) he (mem_closedBall_self (exp_pos _).le)
    (show z ∈ closedBall (0:ℂ) (region x) by simpa using hz)
  rw [show F 0 = 0 by simp [F,hg.zero,ht.zero],sub_zero,sub_zero] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_)
  rw [region,← exp_add, exp_le_exp]; linarith [A.slack]

theorem track {z : ℂ} (hz : ‖z-t‖ ≤ exp (-log C.R)) :
    ‖g^[j] z / w - 1‖ ≤ 3 * epsilon x.d := by
  let e := fun i : ℕ => exp (-0.05*log C.R + i*(x.d:ℝ)^4)
  have hlim (i : ℕ) (hi : i ≤ j) : e i ≤ exp (-0.04 * log C.R) := by
    have h1 : (i:ℝ) ≤ (x.d:ℝ)^3 := by exact_mod_cast hi.trans ht.limit
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (x.d:ℝ)^4)
    rw [← pow_add] at h2
    exact exp_le_exp.mpr (by norm_num at h2; linarith [A.slack, A.hc.r_large A.hd])
  have hr := A.hc.r_large A.hd
  have hb (i : ℕ) (hi : i ≤ j) : ‖g^[i] z - P^[i] t‖ ≤ e i := by
    induction i with
    | zero =>
      simp only [Function.iterate_zero_apply,e,Nat.cast_zero,zero_mul,add_zero]
      exact hz.trans (exp_le_exp.mpr (by linarith))
    | succ i ih =>
      have hit : i ≤ j := by omega
      have hh := ih hit
      have h1 := (hlim i hit).trans (exp_le_one_iff.mpr (by linarith))
      have h2 : exp (0.60*x.L) + 1 ≤ region x := by
        have hL : x.L ≤ (x.d:ℝ)^2 := A.legal.upper
        linarith [one_le_exp_iff.mpr (show 0 ≤ 0.60*x.L by linarith [A.legal.L_pos]),
          show 2*exp (0.60*x.L) ≤ region x from exp_margin (by norm_num)
            (by linarith [A.legal.L_ge,A.hd.big])]
      have hp := ht.bounded i hit
      have hg' : ‖g^[i] z‖ ≤ region x := by
        linarith [norm_sub_norm_le (g^[i] z) (P^[i] t)]
      have hm (w : ℂ) (hw : w ∈ closedBall (0:ℂ) (region x)) :
          ‖deriv P w‖ ≤ exp (10000*(x.d:ℝ)^3) := by
        rw [ht.deriv]; exact A.local_max (by simpa using hw)
      have hdif := (convex_closedBall (0:ℂ) (region x)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => ht.entire z) hm
        (show P^[i] t ∈ closedBall (0:ℂ) (region x) by rw [mem_closedBall,dist_zero_right];linarith)
        (show g^[i] z ∈ closedBall (0:ℂ) (region x) by simpa using hg')
      have h3 := hdif.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
      have h4 := A.local_error hg ht hg'
      have h5 : exp (-0.05*log C.R) ≤ exp (10000*(x.d:ℝ)^3)*e i := by
        rw [show e i = _ from rfl,← exp_add,exp_le_exp]
        linarith [show 0 ≤ (i:ℝ)*(x.d:ℝ)^4 by positivity,show 0 ≤ (x.d:ℝ)^3 by positivity]
      have h6 : 2 * (exp (10000*(x.d:ℝ)^3)*e i) ≤ e (i+1) := by
        unfold e; rw [← exp_add, Nat.cast_add,Nat.cast_one]
        apply exp_margin (by norm_num)
        rw [pow_succ (x.d:ℝ) 3]
        linarith [mul_le_mul_of_nonneg_left A.hd.big (by positivity : 0 ≤ (x.d:ℝ)^3),
          one_le_pow₀ A.hd.one (n:=3)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      apply (norm_sub_le_norm_sub_add_norm_sub _ (P (g^[i] z)) _).trans
      linarith
  have hw : 1 ≤ ‖w‖ := by rw [ht.size]; exact one_le_exp_iff.mpr (by linarith [A.legal.L_pos])
  rw [div_sub_one (norm_pos_iff.mp (zero_lt_one.trans_le hw)),norm_div]
  have hu := hb j le_rfl
  rw [ht.target] at hu
  refine (div_le_self (norm_nonneg _) hw).trans (hu.trans ((hlim j le_rfl).trans ?_))
  have hs : exp (-0.04*log C.R) ≤ epsilon x.d := by
    apply exp_le_exp.mpr
    linarith [A.log_cost,A.legal.L_ge,rpow_le_self_of_one_le A.hd.one (by norm_num : (0.95:ℝ) ≤ 1)]
  linarith [exp_pos (-0.04*log C.R)]

end Ready
end Baker.Web
#print axioms Baker.Web.Ready.track
