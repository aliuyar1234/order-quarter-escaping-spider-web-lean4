module

public import Audit.Inverse
import Mathlib.Topology.Connected.PathConnected

/-! Section 7. The returned path is made in the log plane, so joining its
start to zero in a small disk preserves the continuous logarithm. -/

@[expose] public section

open Set Real Metric
open scoped unitInterval

namespace Baker

theorem back {H : Set ℂ} {g : ℂ → ℂ} (hH : g ⁻¹' H ⊆ H) (n : ℕ) : g^[n] ⁻¹' H ⊆ H := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact fun _ h => hH (ih h)

private def Allowed (c : ℂ) (d : ℕ) (H : Set ℂ) := {Z : ℂ |
  c * Complex.exp Z ∈ H ∧ |Z.im| ≤ eta d ∧
    (epsilon d / 2 ≤ ‖Complex.exp Z - 1‖ → |Z.im| ≤ 20 * Z.re)}

private theorem stop {c w : ℂ} {d q : ℕ} {E : ℝ} {H : Set ℂ}
    (hc : 1 < ‖c‖) (ht : 1 < target d q E) (hD : disk c d ⊆ H)
    (hp : JoinedIn (Allowed c d H) 0 w) (hw : ‖c‖ ^ target d q E ≤ ‖c * Complex.exp w‖) :
    request c d q E H := by
  obtain ⟨p, hp⟩ := hp
  have hγ : Continuous (fun t => c * Complex.exp (p t)) := continuous_const.mul p.continuous.cexp
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hγ.norm (show ‖c‖ ^ target d q E ∈ _ from
    ⟨by simpa using self_le_rpow_of_one_le hc.le ht.le, by simpa using hw⟩)
  have hc' := norm_pos_iff.mp (zero_lt_one.trans hc)
  refine ⟨hD, fun t => c * Complex.exp (p (t*s)), fun t => p (t*s),
    hγ.comp (continuous_id.mul continuous_const), p.continuous.comp (continuous_id.mul continuous_const),
    by simp, by simp, ?_, by simpa using hs, fun t => ⟨rfl, (hp _).2.1, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩; exact (hp _).1
  rw [mul_div_cancel_left₀ _ hc']; exact (hp _).2.2

private theorem join_start {c w : ℂ} {d : ℕ} {H : Set ℂ} (hc : 1 < ‖c‖)
    (hD : disk c d ⊆ H) (hε : epsilon d ≤ 1/100) (he : epsilon d ≤ eta d)
    (hw : ‖w‖ ≤ epsilon d / 8) : JoinedIn (Allowed c d H) 0 w := by
  have h0 : 0 ∈ closedBall (0:ℂ) (epsilon d / 8) :=
    mem_closedBall_self (div_nonneg (exp_pos _).le (by norm_num))
  have hp := (convex_closedBall (0:ℂ) (epsilon d / 8)).isPathConnected ⟨_, h0⟩
  refine (hp.joinedIn 0 h0 w (by simpa using hw)).mono ?_
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have e : 0 < epsilon d := exp_pos _
  have hh := Complex.norm_exp_sub_one_le (by linarith : ‖z‖ ≤ 1)
  refine ⟨hD ?_, (Complex.abs_im_le_norm _).trans (by linarith), fun h => by linarith⟩
  rw [disk, mem_ball, dist_eq_norm, ← mul_sub_one, norm_mul]
  exact mul_lt_mul_of_pos_left (by linarith) (zero_lt_one.trans hc)

private theorem cone {u e : ℂ} {a ε : ℝ} (hu : |u.im| ≤ 8*u.re)
    (he : ‖e‖ ≤ ε/100) (ha : 1 ≤ a) (hε : ε ≤ 1/100)
    (h : ε/2 ≤ ‖Complex.exp ((u+e) / a) - 1‖) :
    |((u+e) / (a:ℂ)).im| ≤ 20*((u+e) / (a:ℂ)).re := by
  have hp : 0 < a := by linarith
  have hl : ε/4 ≤ ‖(u+e) / (a:ℂ)‖ := by
    by_contra! hlt
    linarith [Complex.norm_exp_sub_one_le (show ‖(u+e) / (a:ℂ)‖ ≤ 1 by linarith)]
  rw [norm_div, Complex.norm_real, norm_of_nonneg hp.le] at hl
  have hr : 0 ≤ u.re := by linarith [abs_nonneg u.im]
  have hn := Complex.norm_le_abs_re_add_abs_im u
  rw [abs_of_nonneg hr] at hn
  have hs := hl.trans (div_le_self (norm_nonneg _) ha)
  have hi := (abs_add_le u.im e.im).trans (add_le_add hu ((Complex.abs_im_le_norm e).trans he))
  rw [Complex.div_ofReal_im, Complex.div_ofReal_re, abs_div, abs_of_pos hp, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hp, Complex.add_im, Complex.add_re]
  linarith [norm_add_le u e, (abs_le.mp (Complex.abs_re_le_norm e)).1, norm_nonneg e]

namespace Trial

/-- A path at time k, written relative to the exact model, before return.
Only the log displacements along the path need lie in a cone. -/
def Route (C : Trial) (x : Input) (H : Set ℂ) := ∃ V : I → ℂ, Continuous V ∧
  ‖V 0‖ ≤ epsilon x.d / 1000 ∧ x.ν * log C.R ≤ x.u x.k + (V 1).re ∧
  ∀ t, x.model C.t x.k * Complex.exp (V t) ∈ H ∧
    (V t).re ≤ 1.5 * log C.R ∧ |(V t).im| ≤ 5 ∧ |(V t - V 0).im| ≤ 8*(V t - V 0).re

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d) (hs : x.Scale (log C.R))

theorem Perturb.enter_norm (hp : C.Perturb x g b) : ‖C.entrance x b‖ = ‖x.y‖ := by
  rw [entrance, norm_mul, norm_mul, hp.unit, C.unit, one_mul, one_mul]

include h hx hd hs

theorem Perturb.return_path (hp : C.Perturb x g b) (ho : C.Output x) {H : Set ℂ}
    (hH : g ⁻¹' H ⊆ H) (hD : disk (C.entrance x b) x.d ⊆ H) (hv : C.Route x H) :
    request (C.entrance x b) x.d x.q x.E H := by
  obtain ⟨V, hv, hv0, hv1, hV⟩ := hv
  have hε := (Input.Legal.eps_tube hd).trans (Input.Legal.tube_small hd)
  have ha : 1 ≤ (x.d : ℝ)^x.k := one_le_pow₀ hd.one
  have ha' := zero_lt_one.trans_le ha
  have hl (t) : -1 ≤ (V t).re := by
    have hh : 0 ≤ (V t - V 0).re := by linarith [(hV t).2.2.2, abs_nonneg (V t - V 0).im]
    rw [Complex.sub_re] at hh
    linarith [(abs_le.mp (Complex.abs_re_le_norm (V 0))).1]
  obtain ⟨e, he, eq⟩ := (hp.inner h hx hd ho).inverse h hx hd hs hv hl (fun t => (hV t).2.1)
  let Z := fun t => (V t + e t) / (((x.d : ℝ)^x.k : ℝ) : ℂ)
  have hz : Continuous Z := (hv.add he).div_const _
  have hc : 1 < ‖C.entrance x b‖ := by rw [hp.enter_norm]; linarith [hx.scale, hx.degree]
  have hz0 : ‖Z 0‖ ≤ epsilon x.d / 8 := by
    rw [show Z 0 = _ from rfl, norm_div, Complex.norm_real, norm_of_nonneg ha'.le]
    exact (div_le_self (norm_nonneg _) ha).trans (by linarith [norm_add_le (V 0) (e 0), (eq 0).1, norm_nonneg (V 0)])
  have hp' : JoinedIn (Allowed (C.entrance x b) x.d H) (Z 0) (Z 1) := by
    refine ⟨⟨⟨Z, hz⟩, rfl, rfl⟩, fun t => ?_⟩
    change Z t ∈ _
    refine ⟨back hH x.k ?_, ?_, ?_⟩
    · rw [mem_preimage, show Z t = _ from rfl, (eq t).2]
      exact (hV t).1
    · rw [show Z t = _ from rfl, Complex.div_ofReal_im, abs_div, abs_of_pos ha',
        div_le_iff₀ ha', mul_comm (eta x.d), Complex.add_im]
      linarith [abs_add_le (V t).im (e t).im, (hV t).2.2.1, Complex.abs_im_le_norm (e t),
        (eq t).1, Input.Legal.k_eta hd]
    rw [show Z t = (V t - V 0 + (V 0 + e t)) / (((x.d : ℝ)^x.k : ℝ) : ℂ) by unfold Z; ring]
    exact cone (hV t).2.2.2 (by linarith [norm_add_le (V 0) (e t), (eq t).1, norm_nonneg (V 0)]) ha hε
  apply stop hc hx.target_lo hD ((join_start hc hD hε (Input.Legal.eps_eta hd) hz0).trans hp')
  have hy : 0 < ‖x.y‖ := by linarith [hx.scale, hx.degree]
  rw [norm_mul, hp.enter_norm, rpow_def_of_pos hy, Complex.norm_exp,
    ← log_le_log_iff (exp_pos _) (mul_pos hy (exp_pos _)), log_exp, log_mul hy.ne' (exp_pos _).ne', log_exp]
  change x.L * x.T ≤ x.L + (Z 1).re
  rw [show Z 1 = _ from rfl, Complex.div_ofReal_re, Complex.add_re, ← sub_le_iff_le_add', le_div_iff₀ ha']
  have hb := hs.base_bounds hx hd
  have ht := hb.2.2
  have hr : 1000000 ≤ log C.R := hd.big.trans (hx.L_ge.trans ((hx.base_ge _).trans hb.1))
  have hu := (hx.u_bounds hd x.k).2
  unfold Input.base at ht hu
  linarith [hb.1, (abs_le.mp (Complex.abs_re_le_norm (e 1))).1, (eq 1).1,
    show (x.d:ℝ)^x.k * x.L ≤ log C.R from hb.1]

end Trial
end Baker

#print axioms Baker.Trial.Perturb.return_path
