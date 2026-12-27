module

public import Audit.Boundary
public import Audit.Ramified
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The concrete target of the ramified lift. We can use a smaller sector
than in the manuscript: the angle relative to the critical value is < 0.6.
In log coordinates the target is an open rectangle containing zero. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Input

def box (x : Input) (V : ℂ) := {z : ℂ |
  2*x.d*x.L < z.re + log ‖V‖ ∧ z.re < log 2 ∧ |z.im| < 0.6}

def sector (x : Input) (V : ℂ) := (fun z => Complex.exp z * V) '' x.box V

variable {x : Input} {V w : ℂ}

theorem box_open : IsOpen (x.box V) :=
  (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

theorem box_convex : Convex ℝ (x.box V) := by
  rintro z ⟨hz, hz', hi⟩ w ⟨hw, hw', hj⟩ a b ha hb hab
  have mix {l u v : ℝ} (hu : u < l) (hv : v < l) : a*u + b*v < l := by
    have hr := mul_nonneg hb (sub_pos.mpr hv).le
    rcases ha.eq_or_lt with he | ht
    · subst a; simp at hab; simpa [hab]
    linarith [mul_pos ht (sub_pos.mpr hu), congrArg (· * l) hab]
  simp only [box, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, abs_lt]
  refine ⟨?_, mix hz' hw', ?_, mix (abs_lt.mp hi).2 (abs_lt.mp hj).2⟩
  · linarith [mix (l := log ‖V‖ - 2*x.d*x.L) (u := -z.re) (v := -w.re) (by linarith) (by linarith)]
  · linarith [mix (l := 0.6) (u := -z.im) (v := -w.im)
      (by linarith [(abs_lt.mp hi).1]) (by linarith [(abs_lt.mp hj).1])]

theorem sector_open (hv : V ≠ 0) : IsOpen (x.sector V) := by
  change IsOpen ((Homeomorph.mulRight₀ V hv ∘ Complex.exp) '' x.box V)
  rw [image_comp]
  exact (Homeomorph.mulRight₀ V hv).isOpenMap _ (Complex.isOpenMap_exp _ box_open)

theorem box_log (hv : V ≠ 0) {z : ℂ} (hz : z ∈ x.box V) :
    Complex.log (Complex.exp z * V / V) = z := by
  rw [mul_div_cancel_right₀ _ hv]
  have h := abs_lt.mp hz.2.2
  exact Complex.log_exp (by linarith [two_le_pi]) (by linarith [two_le_pi])

theorem sector_log (hv : V ≠ 0) : (fun w => Complex.log (w/V)) '' x.sector V = x.box V := by
  ext z
  constructor
  · rintro ⟨_, ⟨v, hv', rfl⟩, rfl⟩; simpa only [box_log hv hv'] using hv'
  · exact fun hz => ⟨_, mem_image_of_mem _ hz, box_log hv hz⟩

theorem sector_slit (hv : V ≠ 0) (hw : w ∈ x.sector V) : w/V ∈ Complex.slitPlane := by
  have hh : Complex.log (w/V) ∈ x.box V := by rw [← sector_log hv]; exact mem_image_of_mem _ hw
  obtain ⟨z, _, rfl⟩ := hw
  rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im]
  exact ⟨ne_of_lt (lt_trans (abs_lt.mp hh.2.2).2 (by linarith [two_le_pi])),
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hv) hv⟩

theorem sector_bounds (hv : V ≠ 0) (hw : w ∈ x.sector V) :
    exp (2*x.d*x.L) < ‖w‖ ∧ ‖w‖ < 2*‖V‖ := by
  obtain ⟨z, ⟨h₁, h₂, _⟩, rfl⟩ := hw
  rw [norm_mul, Complex.norm_exp]
  have h := norm_pos_iff.mpr hv
  exact ⟨by simpa only [exp_add, exp_log h] using exp_lt_exp.mpr h₁,
    mul_lt_mul_of_pos_right ((lt_log_iff_exp_lt (by norm_num)).mp h₂) h⟩

end Baker.Input

namespace Baker.Trial

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hd hx ho hp

theorem Perturb.previous : x.Fits g (b*C.rot) := by
  obtain ⟨e, he, herr, eq⟩ := hp.err
  obtain ⟨hs, ht⟩ := h.next hd hx 0 0
  refine ⟨hp.entire, hp.zero, by rw [norm_mul, hp.unit, C.unit, one_mul], ?_,
    fun z => C.left.val z * C.right.val z * (1 + e z) - 1, ?_, ?_, ?_⟩
  · rw [show b*C.rot-1 = b*(C.rot-1)+(b-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hp.unit, one_mul]; linarith [hp.rot, h.smallRot hd, norm_nonneg (b-1)]
  · unfold Factor.val; fun_prop
  · intro z hz
    have hh := hz.trans ((h.oldB hd hx).trans (rpow_le_rpow_of_exponent_le h.one.le
      (by norm_num : (1:ℝ)/4 ≤ 0.74)))
    have he' : ‖1+e z-1‖ ≤ x.δ/2 := by
      rw [add_sub_cancel_left]; exact (herr z (hz.trans (h.grow hd hx ho 0 0))).trans ht
    exact (near_one (h.smallPair_inner hd z hh) he' (by linarith [hx.error])).trans (by linarith)
  intro z; rw [eq, h.derivative, Q']; ring

theorem Perturb.excludes {z : ℂ} (hz : g z ∈ x.sector (g C.h)) : ‖x.y‖ < ‖z‖ := by
  have h₁ := (Input.sector_bounds (hp.critical_log h hd hx ho).1 hz).1
  by_contra! hh
  have hy : 1 ≤ ‖x.y‖ := by linarith [hx.scale, hx.degree]
  have h₂ := hx.bound (hp.previous h hd hx ho) le_rfl (self_le_rpow_of_one_le hy hx.target_lo.le) z hh
  rw [show 2*(x.d:ℝ) = ((2*x.d:ℕ):ℝ) by push_cast; rfl, exp_natCast_mul, Input.L,
    exp_log (zero_lt_one.trans_le hy)] at h₁
  exact h₁.not_ge h₂

theorem Perturb.sheet : Sheet g C.h (4*C.R) (x.sector (g C.h)) := by
  obtain ⟨hv, h₁, _⟩ := hp.critical_log h hd hx ho
  refine ⟨hp.entire, by change C.R < _; linarith [h.one], ?_, Input.sector_open hv,
    fun _ => Input.sector_slit hv, by rw [Input.sector_log hv]; exact Input.box_convex,
    fun z hz hw => (hp.outer_circle h hd hx ho hz).not_ge (Input.sector_bounds hv hw).2.le, ?_⟩
  · refine ⟨0, ⟨?_, by simpa using log_pos (by norm_num : (1:ℝ) < 2), by norm_num⟩, by simp⟩
    have hm : x.L ≤ (x.d:ℝ)^2 := hx.upper
    nlinarith [mul_le_mul_of_nonneg_left (show 1000 * x.L ≤ log C.R by linarith [h.r_big hd])
      (Nat.cast_nonneg (α := ℝ) x.d), hx.L_pos, hd.big, Complex.zero_re]
  intro z hz hw hn
  have hy := hp.excludes h hd hx ho hw
  have hX : ‖z‖ < ‖C.X‖ := by nlinarith [h.far hd, h.one]
  have hP : x.P' z ≠ 0 := by
    have hd' : x.d ≠ 0 := by have := hx.big; omega
    refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd') hx.nz) (Finset.prod_ne_zero_iff.mpr ?_)
    intro i _; apply sub_ne_zero.mpr
    have hh : exp (log ‖x.y‖ / 10) ≤ ‖x.y‖ := by
      rw [← le_log_iff_exp_le (by linarith [hx.scale, hx.degree])]; linarith [hx.lower, hx.degree]
    exact fun he => hy.not_ge (he.symm ▸ (hx.old i).trans hh)
  have hf {w : ℂ} (hw : w ≠ 0) (hz : z ≠ w) : 1-z/w ≠ 0 :=
    sub_ne_zero.mpr fun he => hz ((div_eq_one_iff_eq hw).mp he.symm)
  have hq : C.Q' x z ≠ 0 := by
    have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
    exact mul_ne_zero (mul_ne_zero hr hP) (mul_ne_zero (pow_ne_zero _ (hf h.nz.1 hn))
      (pow_ne_zero _ (hf h.nz.2 (fun he => hX.ne (congrArg norm he)))))
  obtain ⟨e, _, herr, eq⟩ := hp.err
  have he := (herr z (hX.le.trans ho.domain)).trans (h.next hd hx 0 0).2
  have hne : 1+e z ≠ 0 := by
    intro heq
    have hg : ‖1+e z-1‖ ≤ x.δ/2 := by rw [add_sub_cancel_left]; exact he
    rw [heq, zero_sub, norm_neg, norm_one] at hg; linarith [hx.error]
  rw [eq, h.derivative]
  exact mul_ne_zero (mul_ne_zero (norm_pos_iff.mp (by rw [hp.unit]; norm_num)) hq) hne

end Baker.Trial

#print axioms Baker.Trial.Perturb.sheet
