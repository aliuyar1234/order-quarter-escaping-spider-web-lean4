module

public import Audit.Exit

/-! Contraction at X. The fixed small relative radius avoids a little-o
hypothesis on the incoming point. The m-fold zero pays for the size of K
relative to Y as well as the output disk radius. -/

@[expose] public section

open Real Set Metric

namespace Baker

noncomputable def narrow := exp (-100000000)

theorem narrow_pos : 0 < narrow := exp_pos _
theorem narrow_small : narrow ≤ 1/100 := small_exp (by norm_num)

namespace Trial

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x)

theorem Perturb.exit_norm (hp : C.Perturb x g b) : ‖C.exit x b‖ = ‖C.Y x‖ := by
  rw [exit, norm_mul, hp.unit, one_mul]

include h hd

theorem Placed.delta : (C.out x 0 0).δ ≤ exp (-20 * C.p) := by
  have hh : 20 ≤ (C.D x : ℝ) := by linarith [(h.degree_bounds hd).1, h.p_big hd]
  apply exp_le_exp.mpr
  change -((C.D x : ℝ)^4) ≤ _
  have hb := pow_le_pow_right₀ (by linarith : 1 ≤ (C.D x : ℝ)) (by norm_num : (2:ℕ) ≤ 4)
  nlinarith [(h.degree_bounds hd).1]

include ho

theorem Perturb.normalized (hp : C.Perturb x g b) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    ∃ e : ℂ, ‖e‖ ≤ exp (-20 * C.p) ∧ deriv (C.rescale x g) v =
      b * deriv (C.rescale x (C.Q x)) v * (1 + e) := by
  obtain ⟨e, _, he, eq⟩ := hp.err
  have hu : ‖C.X * v‖ ≤ (C.out x 0 0).B := by
    rw [norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans ((h.X_Y hd ho).trans ho.B_large)
  refine ⟨e (C.X * v), (he _ hu).trans (h.delta hd), ?_⟩
  rw [C.rescale_deriv x hp.entire, C.rescale_deriv x (C.polynomial x).1, eq,
    (C.polynomial x).2.2, h.derivative]
  ring

include hx

theorem Perturb.center (hp : C.Perturb x g b) :
    ‖(g C.X - C.exit x b) / C.K x‖ ≤ exp (-10 * C.p) := by
  let P := C.rescale x (C.Q x)
  let F := C.rescale x g
  let A := fun t => F t - b * P t
  have hP : Differentiable ℂ P := C.rescale_diff x (C.polynomial x).1
  have hF : Differentiable ℂ F := C.rescale_diff x hp.entire
  have hdA (t) : HasDerivAt A (deriv F t - b * deriv P t) t :=
    (hF t).hasDerivAt.sub ((hP t).hasDerivAt.const_mul b)
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv A t‖ ≤ exp (-10 * C.p) := by
    obtain ⟨e, he, heq⟩ := hp.normalized h hd ho (v := t)
      (by rw [Complex.norm_real, norm_of_nonneg ht.1]; linarith [ht.2])
    change deriv F t = b * deriv P t * (1+e) at heq
    rw [(hdA t).deriv, heq, mul_one_add, add_sub_cancel_left, norm_mul, norm_mul, hp.unit, one_mul]
    have hq := (h.peak_radial hd hx ht).trans (pow_exp (b := 1)
      (by linarith [ht.1]) (by linarith [ht.2]) _)
    exact (mul_le_mul hq he (norm_nonneg _) (exp_pos _).le).trans
      (by rw [← exp_add, exp_le_exp]; linarith [(h.count_bounds hd).2, h.p_big hd])
  have hh := along (fun t => (hdA t).differentiableAt) zero_le_one ha
  have h0 : A 0 = 0 := by simp [A, F, P, rescale, hp.zero, (C.polynomial x).2.1]
  have h1 : A 1 = (g C.X - C.exit x b) / C.K x := by
    simp [A, F, P, rescale, exit, Y, sub_div, mul_div_assoc]
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, h0, h1, sub_zero, mul_one] using hh

theorem Perturb.variation (hp : C.Perturb x g b) {v : ℂ} (hv : ‖v-1‖ ≤ narrow) :
    ‖(g (C.X * v) - g C.X) / C.K x‖ ≤ exp (-10 * C.p) := by
  have hb (w : ℂ) (hw : w ∈ closedBall (1:ℂ) narrow) :
      ‖deriv (C.rescale x g) w‖ ≤ exp (-10 * C.p) := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h2 : ‖w‖ ≤ 2 := by
      have := norm_sub_norm_le w 1; rw [norm_one] at this; linarith [narrow_small]
    obtain ⟨e, he, heq⟩ := hp.normalized h hd ho h2
    rw [heq, norm_mul, norm_mul, hp.unit, one_mul]
    have h3 : ‖1+e‖ ≤ 2 := by
      have := norm_add_le (1:ℂ) e; rw [norm_one] at this
      linarith [exp_le_one_iff.mpr (show -10 * (C.p:ℝ) ≤ 0 by have := h.p_big hd; linarith),
        exp_le_one_iff.mpr (show -20 * (C.p:ℝ) ≤ 0 by have := h.p_big hd; linarith)]
    have h4 := (h.peak_bound hd hx w).trans (mul_le_mul
      (pow_exp (b := 2) (by positivity) (by linarith) _)
      (pow_le_pow_left₀ (norm_nonneg _) (by rwa [norm_sub_rev] : ‖1-w‖ ≤ narrow) _)
      (by positivity) (exp_pos _).le)
    apply le_trans (mul_le_mul h4 h3 (norm_nonneg _) (mul_nonneg (exp_pos _).le (pow_nonneg narrow_pos.le _)))
    rw [narrow, ← exp_natCast_mul, ← exp_add, mul_comm]
    exact exp_margin (by norm_num) (by linarith [(h.count_bounds hd).2, h.m_p hd, h.p_big hd])
  have hF := C.rescale_diff x hp.entire
  have hi := (convex_closedBall (1:ℂ) narrow).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hF t) hb (mem_closedBall_self narrow_pos.le) (by rwa [mem_closedBall, dist_eq_norm] :
      v ∈ closedBall (1:ℂ) narrow)
  rw [rescale, rescale, mul_one, ← sub_div] at hi
  exact hi.trans (mul_le_of_le_one_right (exp_pos _).le (by linarith [narrow_small]))

theorem Perturb.trap (hp : C.Perturb x g b) {z : ℂ} (hz : ‖z / C.X - 1‖ ≤ narrow) :
    g z ∈ disk (C.exit x b) (C.D x) := by
  have hv := hp.variation h hd hx ho hz
  rw [mul_div_cancel₀ _ h.nz.2] at hv
  have hc := hp.center h hd hx ho
  have he := (norm_add_le ((g z - g C.X) / C.K x) ((g C.X - C.exit x b) / C.K x)).trans (add_le_add hv hc)
  rw [← add_div, sub_add_sub_cancel, norm_div] at he
  have hD := (h.degree_bounds hd).2
  have h1 : 1 ≤ (C.D x : ℝ) := by linarith [(h.degree_bounds hd).1, h.p_big hd]
  have h2 := rpow_le_self_of_one_le h1 (by norm_num : (0.95:ℝ) ≤ 1)
  have h3 : exp (-10 * C.p) + exp (-10 * C.p) < exp (-0.25 * C.p) * epsilon (C.D x) := by
    rw [epsilon, ← exp_add]
    linarith [exp_margin (a := -10*C.p) (b := -0.25*C.p + -((C.D x:ℝ) ^ (0.95:ℝ)))
      (by norm_num : (0:ℝ) < 3) (by linarith [h.p_big hd]), exp_pos (-10*C.p)]
  have hl := (h.peak_size hd hx).1
  rw [norm_div] at hl
  have hh := he.trans_lt (h3.trans_le (mul_le_mul_of_nonneg_right hl (exp_pos _).le))
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (norm_pos_iff.mpr (h.K_ne hd hx))] at hh
  rwa [disk, mem_ball, dist_eq_norm, hp.exit_norm]

end Trial
end Baker

#print axioms Baker.Trial.Perturb.trap
