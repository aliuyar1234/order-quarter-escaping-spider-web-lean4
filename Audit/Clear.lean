module

public import Audit.Regular

/-! The regular inverse on the short sector avoids the component through h.
At any point of the opposite ray mapping into the target the logarithms
agree as complex numbers, not just modulo the exponential period. -/

@[expose] public noncomputable section

open Set Filter Topology Real

namespace Baker

theorem Expands.cont {T : Type*} [TopologicalSpace T] {v : T} {F : T → ℂ → ℂ} {S : T → Set ℂ}
    {u w : T → ℂ} {A : ℝ} (h : ∀ t, Expands (F t) (S t) A)
    (hu : ∀ t, u t ∈ S t) (he : ∀ t, F t (u t) = w t) (hw : ContinuousAt w v)
    (hs : ∀ᶠ t in 𝓝 v, u v ∈ S t) (hc : ContinuousAt (fun t => F t (u v)) v) :
    ContinuousAt u v := by
  have ha := (h v).pos
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t => ‖w t - F t (u v)‖ / A) (𝓝 v) (𝓝 (‖w v - F v (u v)‖ / A)) :=
    ((hw.sub hc).norm.div_const A).tendsto
  simp only [he, sub_self, norm_zero, zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hs] with t ht
  rw [dist_eq_norm, le_div_iff₀ ha, mul_comm, ← he t]
  exact (h t).bound ht (hu t)

namespace Trial

def summit (C : Trial) (x : Input) (g : ℂ → ℂ) := Complex.log (g C.h / C.basis x)

variable {C : Trial} {x : Input} {N : ℕ} {b : ℂ} {g : ℂ → ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hd

theorem Placed.minor {z : ℂ} (hz : ‖z‖ ≤ 4*C.R) :
    C.m*|(Complex.log (1-z/C.X)).im| ≤ 0.001 := by
  have hn := norm_pos_iff.mpr h.nz.2
  have hu : ‖1-z/C.X-1‖ ≤ 4*(C.R/‖C.X‖) := by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hz hn.le
  have hh := (Complex.abs_im_le_norm _).trans (log_near_one hu (by linarith [(h.tiny hd).1])).2
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) C.m)).trans
  have hl : 1000*(C.m:ℝ) ≤ C.count x := by linarith [C.m_bounds.2, (h.count_bounds hd).1, h.p_big hd]
  linarith [mul_le_mul_of_nonneg_right hl (div_nonneg (zero_lt_one.trans h.one).le hn.le), (h.tiny hd).2]

include hx ho hp

theorem Perturb.summit : |(C.summit x g).im| ≤ 0.001 ∧
    (C.summit x g).re = log ‖g C.h‖ - log ‖C.basis x‖ ∧
    Complex.exp (C.summit x g) = g C.h / C.basis x := by
  have hv := (hp.critical_log h hd hx ho).1
  have hb := h.basis_ne hd hx
  refine ⟨?_, by rw [Trial.summit, Complex.log_re, norm_div, log_div (norm_ne_zero_iff.mpr hv)
    (norm_ne_zero_iff.mpr hb)], Complex.exp_log (div_ne_zero hv hb)⟩
  have hi := (Complex.abs_im_le_norm _).trans (log_near_one (hp.critical_value h hd hx ho)
    (by linarith [narrow_precise])).2
  have hm := h.mass_pos hd
  have he := Complex.arg_mul_ofReal (g C.h / C.V₀ x) hm
  rw [V₀, div_mul_eq_div_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')] at he
  rw [V₀, div_mul_eq_div_div] at hi
  rw [Trial.summit, Complex.log_im, he, ← Complex.log_im]
  linarith [narrow_precise]

private theorem ray_phase {t : ℝ} (ht : (t:ℂ) ∈ C.lane x (4*C.R)) : |(C.regular x g t).im| ≤ 0.3 := by
  have he := ((h.short hd hx ho).info h hd hx hp ht).res.angle
  have hr : (Complex.log (1+Complex.exp t)).im = 0 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by positivity), Complex.ofReal_im]
  have ha := h.minor hd (h.west_range (by linarith [h.one]) ht).2
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) C.m), ← abs_mul] at ha
  simp only [regular, chart, Complex.add_im, westPhase, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_im, hr, mul_zero, zero_mul, zero_add, add_zero] at he ⊢
  exact (abs_add_le _ _).trans (by linarith)

theorem Perturb.clear : C.clear x g := by
  let S := x.sector (g C.h)
  let W := fun w : S => Complex.log ((w:ℂ) / g C.h) + C.summit x g
  have hv := (hp.critical_log h hd hx ho).1
  have hb := h.basis_ne hd hx
  have ha := hp.sheet h hd hx ho
  have hi := hp.summit h hd hx ho
  have hc := h.short hd hx ho
  have hW : Continuous W := ((continuous_subtypeVal.div_const _).clog
    (fun w : S => ha.slit _ w.property)).add continuous_const
  have he (w : S) : Complex.exp (W w) = w.val / C.basis x := by
    rw [show W w = _ from rfl, Complex.exp_add, hi.2.2, Complex.exp_log
      (Complex.slitPlane_ne_zero (ha.slit _ w.property))]; field_simp
  have arg (w : S) : |(W w).im| ≤ 1 := by
    have hw : Complex.log (w.val/g C.h) ∈ x.box (g C.h) := by
      rw [← Input.sector_log hv]; exact mem_image_of_mem _ w.property
    rw [show W w = _ from rfl, Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith [hw.2.2, hi.1])
  have ex (w : S) : ∃ Z ∈ C.lane x (4*C.R), C.regular x g Z = W w := by
    have hw := Input.sector_bounds hv w.property
    have hn := (exp_pos _).trans hw.1
    have hr : (W w).re + log ‖C.basis x‖ = log ‖w.val‖ := by
      unfold W; rw [Complex.add_re, hi.2.1, Complex.log_re, norm_div,
        log_div hn.ne' (norm_ne_zero_iff.mpr hv)]; ring
    apply hc.solve h hd hx hp ho _ _ (by linarith [arg w])
    · rw [hr]; exact ((lt_log_iff_exp_lt hn).mpr hw.1).le
    intro Z _ hZ; rw [hr]
    exact log_le_log hn (hw.2.trans (hp.outer_circle h hd hx ho hZ)).le
  choose q hq eq using ex
  have hG := hc.expands h hd hx hp
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun v => Expands.cont
    (F := fun _ => C.regular x g) (S := fun _ => C.lane x (4*C.R)) (fun _ => hG)
    hq eq hW.continuousAt (Eventually.of_forall (fun _ => hq v)) continuousAt_const
  have inverse (w : S) : g (C.west (q w)) = w := by
    have hi' := (hc.info h hd hx hp (hq w)).exp
    rw [eq, he] at hi'; exact (div_left_inj₀ hb).mp hi'.symm
  have dis : Disjoint (range (fun w => C.west (q w))) (C.branch x g) := by
    refine ha.avoids (q := fun w => C.west (q w)) (by unfold west; fun_prop) (fun w => ?_) inverse ?_
    · exact lt_of_le_of_ne (h.west_range (by linarith [h.one]) (hq w)).2 fun heq =>
        ha.boundary _ heq ((inverse w).symm ▸ w.property)
    intro hh
    have hn := Complex.slitPlane_ne_zero (fraction (hq ⟨_, ha.value⟩).2).1
    apply hn
    apply mul_left_cancel₀ h.nz.1
    rw [mul_zero, mul_add, mul_one, ← neg_mul_neg]
    unfold west at hh
    linear_combination -hh
  intro z hz
  have hn := (hp.branch_info h hd hx ho hz).1
  by_contra hh
  rw [Complex.mem_slitPlane_iff] at hh
  push Not at hh
  let t := log (-(z/C.h).re)
  have ht : 0 < -(z/C.h).re := by
    have hi' : (z/C.h).re ≠ 0 := fun e => div_ne_zero hn h.nz.1 (Complex.ext e hh.2)
    exact neg_pos.mpr (lt_of_le_of_ne hh.1 hi')
  have hw : C.west t = z := by
    rw [west, ← Complex.ofReal_exp, show exp t = _ from exp_log ht, Complex.ofReal_neg,
      show (↑(z/C.h).re:ℂ) = z/C.h from Complex.ext rfl hh.2.symm, neg_mul_neg, mul_div_cancel₀ _ h.nz.1]
  have ht' : (t:ℂ) ∈ C.lane x (4*C.R) := by
    have hr := h.west_log t
    rw [hw] at hr
    have hu := log_le_log (norm_pos_iff.mpr hn) (branch_mem hz).1.le
    exact ⟨⟨by linarith [(hp.branch_info h hd hx ho hz).2.1], by linarith⟩, by norm_num⟩
  let w : S := ⟨_, (branch_mem hz).2⟩
  have hh' := abs_le.mp (ray_phase h hd hx ho hp ht')
  have hW' := abs_le.mp (arg w)
  have hq' : q w = t := by
    refine hG.inj ht' (hq w) ?_
    rw [eq, ← Complex.log_exp (x := W w) (by linarith [two_le_pi]) (by linarith [two_le_pi]),
      ← Complex.log_exp (x := C.regular x g t) (by linarith [two_le_pi]) (by linarith [two_le_pi]),
      he, (hc.info h hd hx hp ht').exp, hw]
  exact disjoint_left.mp dis (show z ∈ range (fun w => C.west (q w)) from
    ⟨w, (congrArg C.west hq').trans hw⟩) hz

end Trial
end Baker

#print axioms Baker.Trial.Perturb.clear
