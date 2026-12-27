module

public import Audit.Phase
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! A uniform estimate below both new critical scales. We bound the
derivative error on a circle and use the maximum principle before taking
the primitive. The extra factor d costs less than the exponent reserve. -/

@[expose] public section

open Set Real Metric

namespace Baker

theorem small_exp {a : ℝ} (ha : 100 ≤ a) : exp (-a) ≤ 1 / 100 := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp a])

theorem near_one {u v : ℂ} {a b : ℝ} (hu : ‖u - 1‖ ≤ a) (hv : ‖v - 1‖ ≤ b)
    (hb : b ≤ 1) : ‖u*v - 1‖ ≤ 2*a + b := by
  have h : ‖v‖ ≤ 2 := by
    have := norm_sub_norm_le v 1
    rw [norm_one] at this; linarith
  rw [show u*v - 1 = (u-1)*v + (v-1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ hv)
  rw [norm_mul, mul_comm]
  exact mul_le_mul h hu (norm_nonneg _) (by norm_num)

theorem log_near_one {z : ℂ} {e : ℝ} (hz : ‖z-1‖ ≤ e) (he : e ≤ 1/2) :
    z ∈ Complex.slitPlane ∧ ‖Complex.log z‖ ≤ 2*e := by
  have hh := Complex.norm_log_one_add_half_le_self (hz.trans he)
  rw [add_comm, sub_add_cancel] at hh
  have hr := le_trans (Complex.abs_re_le_norm (z-1)) (hz.trans he)
  rw [Complex.sub_re, Complex.one_re] at hr
  exact ⟨Complex.mem_slitPlane_iff.mpr (.inl (by linarith [(abs_le.mp hr).1])),
    by linarith [norm_nonneg (z-1)]⟩

/-- Normalized product outside a disk containing all roots. -/
theorem root_error {d : ℕ} {w : ℂ} {r e : ℝ} (a : Fin d → ℂ) (hw : w ≠ 0) (hr : 0 ≤ r)
    (ha : ∀ j, ‖a j‖ ≤ r) (hm : d * (r / ‖w‖) ≤ e) (he : e ≤ 1) :
    ‖(∏ j, (w - a j)) / w^d - 1‖ ≤ 2 * e := by
  have h := Finset.univ.norm_prod_one_add_sub_one_le (fun j => -(a j / w))
  have hh : ∑ j, ‖-(a j / w)‖ ≤ e := by
    apply le_trans _ hm
    simpa [norm_div] using Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      div_le_div_of_nonneg_right (ha j) (norm_nonneg w))
  have eq (j) : 1 + -(a j/w) = (w - a j) / w := by rw [sub_div, div_self hw, sub_eq_add_neg]
  simp_rw [eq] at h
  rw [Finset.prod_div_distrib, Fin.prod_const] at h
  have hp : 0 ≤ e := le_trans (by positivity) hm
  have h' := (abs_le.mp (abs_exp_sub_one_le (show |e| ≤ 1 by rwa [abs_of_nonneg hp]))).2
  rw [abs_of_nonneg hp] at h'
  exact h.trans (by linarith [exp_le_exp.mpr hh])

theorem primitive_error {g : ℂ → ℂ} {d : ℕ} {A z : ℂ} {e : ℝ} (hg : Differentiable ℂ g)
    (h0 : g 0 = 0) (hd : 0 < d) (ha : A ≠ 0) (hz : z ≠ 0)
    (h : ∀ w : ℂ, ‖w‖ = ‖z‖ →
      ‖deriv g w / (A * (d * w^(d-1))) - 1‖ ≤ e) : ‖g z / (A * z^d) - 1‖ ≤ d * e := by
  let F := fun w : ℂ => g w - A*w^d
  have hf (w) : HasDerivAt F (deriv g w - A * (d * w^(d-1))) w :=
    (hg w).hasDerivAt.sub ((hasDerivAt_pow _ w).const_mul A)
  have hF : Differentiable ℂ F := fun w => (hf w).differentiableAt
  have hp := norm_pos_iff.mpr hz
  have bound (w) (hw : w ∈ closedBall (0:ℂ) ‖z‖) :
      ‖deriv F w‖ ≤ e * (‖A‖ * (d * ‖z‖ ^ (d-1))) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := ‖z‖)) hF.deriv.diffContOnCl ?_ (by rwa [closure_ball _ hp.ne'])
    rw [frontier_ball _ hp.ne']
    intro v hv
    rw [mem_sphere, dist_zero_right] at hv
    have hn : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ hp)
    have hn' : A * (d * v^(d-1)) ≠ 0 := mul_ne_zero ha
      (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hn))
    have hh := h v hv
    rw [div_sub_one hn', norm_div, div_le_iff₀ (norm_pos_iff.mpr hn'), norm_mul A,
      norm_mul, Complex.norm_natCast, norm_pow, hv] at hh
    rw [(hf v).deriv]; exact hh
  have hi := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => hF w) bound (mem_closedBall_self hp.le) (show z ∈ closedBall (0:ℂ) ‖z‖ by simp)
  have hn := mul_ne_zero ha (pow_ne_zero d hz)
  rw [show F 0 = 0 by simp [F, h0, zero_pow hd.ne'], sub_zero, sub_zero] at hi
  rw [div_sub_one hn, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn), norm_mul, norm_pow]
  apply hi.trans
  rw [← mul_pow_sub_one hd.ne' ‖z‖]
  exact le_of_eq (by ring)

namespace Trial

structure Inner (C : Trial) (x : Input) (g : ℂ → ℂ) (b : ℂ) : Prop where
  entire : Differentiable ℂ g
  zero : g 0 = 0
  rot : ‖b-1‖ ≤ exp (-x.L)
  error : ∀ z, ‖z‖ ≤ C.R ^ (0.74 : ℝ) →
    ∃ e : ℂ, ‖e‖ ≤ exp (-x.L) ∧ deriv g z = b * C.Q' x z * (1+e)

theorem innerQ (C : Trial) (x : Input) : C.Inner x (C.Q x) 1 := by
  refine ⟨(C.polynomial x).1, (C.polynomial x).2.1, by simp [(exp_pos _).le], fun z _ => ?_⟩
  exact ⟨0, by simpa using (exp_pos (-x.L)).le, by simp [(C.polynomial x).2.2]⟩

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d)

theorem Output.domain (ho : C.Output x) : ‖C.X‖ ≤ (C.out x 0 0).B := by
  have hl : 0 < log ‖C.Y x‖ := lt_of_lt_of_le (by unfold D; positivity) ho.lower
  have hh := (log_pos_iff (norm_nonneg _)).mp hl
  have he : 1 ≤ exp (2 * (C.D x : ℝ) ^ (1/4 : ℝ)) := one_le_exp_iff.mpr (by positivity)
  exact ho.outer.trans (((le_log_iff_exp_le (zero_lt_one.trans hh)).mp (by linarith)).trans
    (self_le_rpow_of_one_le hh.le he))

include h hx hd

theorem Perturb.inner (hp : C.Perturb x g b) (ho : C.Output x) : C.Inner x g b := by
  have hD : 1 ≤ (C.D x : ℝ) := hd.one.trans (Nat.cast_le.mpr (C.increases x))
  have hs : x.L ≤ (C.D x : ℝ) ^ (0.1 : ℝ) := hx.upper.trans (h.sq_le hd)
  have hb : (C.out x 0 0).σ ≤ exp (-x.L) := exp_le_exp.mpr
    (neg_le_neg (hs.trans (rpow_le_rpow_of_exponent_le hD (by norm_num))))
  have he : (C.out x 0 0).δ ≤ exp (-x.L) := exp_le_exp.mpr (neg_le_neg
    ((hs.trans (rpow_le_self_of_one_le hD (by norm_num))).trans
      (le_self_pow₀ hD (by norm_num : (4:ℕ) ≠ 0))))
  refine ⟨hp.entire, hp.zero, hp.rot.trans hb, ?_⟩
  intro z hz
  obtain ⟨e, _, hm, eq⟩ := hp.err
  have hz' := hz.trans ((rpow_le_self_of_one_le h.one.le (by norm_num)).trans
    (h.distant.trans ho.domain))
  exact ⟨e z, (hm z hz').trans he, by rw [eq, h.derivative]⟩

variable (hi : C.Inner x g b)

include hi

theorem Inner.derivative {w : ℂ} (hw : exp (x.L/2) ≤ ‖w‖) (hh : ‖w‖ ≤ C.R ^ (0.74 : ℝ)) :
    ‖deriv g w / (C.rot*x.a * (x.d * w^(x.d-1))) - 1‖ ≤ 10 * exp (-0.39 * x.L) := by
  have hn := norm_pos_iff.mp ((exp_pos _).trans_le hw)
  have hd' : 0 < (x.d : ℝ) := zero_lt_one.trans_le hd.one
  let e := exp (-0.39 * x.L)
  have he : e ≤ 1 := exp_le_one_iff.mpr (by linarith [hx.L_pos])
  have el : exp (-x.L) ≤ e := exp_le_exp.mpr (by linarith [hx.L_pos])
  have hmass : ((x.d - 1 : ℕ) : ℝ) * (exp (x.L/10) / ‖w‖) ≤ e := by
    apply le_trans (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le x.d 1))
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hw) (by positivity) (by positivity))
    unfold e
    rw [← log_le_iff_le_exp (by positivity), log_mul hd'.ne' (by positivity),
      log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
    have hh' := hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 1)
    rw [rpow_one] at hh'; linarith [hx.L_ge]
  have ho := root_error x.roots hn (exp_pos _).le hx.old hmass he
  have hδ : x.δ ≤ e := by
    apply le_trans _ el
    exact exp_le_exp.mpr (neg_le_neg (hx.upper.trans
      (pow_le_pow_right₀ hd.one (by norm_num : (2:ℕ) ≤ 4))))
  obtain ⟨u, hu, heq⟩ := hi.error w hh
  have hu' : ‖1+u-1‖ ≤ e := by simpa using hu.trans el
  have hp := near_one (h.smallPair_inner hd w hh) hu' he
  have hep : e ≤ 1/100 := by unfold e; rw [neg_mul]; exact small_exp (by linarith [hx.L_ge, hd.big])
  have hb := near_one (hi.rot.trans el) ho (by linarith)
  have hprod := near_one hb hp (by linarith)
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  have hdC : (x.d : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [heq, show b * C.Q' x w * (1 + u) / (C.rot * x.a * (x.d * w^(x.d-1))) =
    b * ((∏ i, (w - x.roots i)) / w^(x.d-1)) * (C.left.val w * C.right.val w * (1+u)) by
    unfold Q' Input.P'; have := hx.nz; field_simp]
  exact hprod.trans (by change _ ≤ 10*e; linarith [show 0 < e from exp_pos _])

theorem Inner.monomial {z : ℂ} (hz : exp (x.L/2) ≤ ‖z‖) (hu : ‖z‖ ≤ C.R ^ (0.74 : ℝ)) :
    ‖g z / (C.rot * x.a * z^x.d) - 1‖ ≤ exp (-0.35 * x.L) := by
  have hn := norm_pos_iff.mp ((exp_pos _).trans_le hz)
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  have hd' : 0 < x.d := by have := hx.big; omega
  apply le_trans (primitive_error hi.entire hi.zero hd' (mul_ne_zero hr hx.nz) hn
    (fun w hw => hi.derivative h hx hd (hz.trans_eq hw.symm) (hw.trans_le hu)))
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (exp_pos _).ne', log_exp]
  have hh := hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 1)
  rw [rpow_one] at hh
  linarith [hd.big, hx.L_ge, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

end Trial
end Baker

#print axioms Baker.Trial.Inner.monomial
