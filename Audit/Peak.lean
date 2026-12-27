module

public import Audit.Spacing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A lower bound for Q(X) without evaluation of a beta integral.
On [0,1/2] use absolute values. On [1/2,1] the normalized derivative
has nonnegative real part and a quantitative lower bound on [.90,.91]. -/

@[expose] public section

open Set Real

namespace Baker

theorem along {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b M : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ‖deriv F t‖ ≤ M) : ‖F b - F a‖ ≤ M * (b-a) := by
  have hb := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => F t) (f' := fun t : ℝ => deriv F t)
    (fun t _ => (hF t).hasDerivAt.comp_ofReal.hasDerivWithinAt) h
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rwa [norm_of_nonneg (sub_nonneg.mpr hab)] at hb

theorem rise {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b M : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, M ≤ (deriv F t).re) : M * (b-a) ≤ (F b).re - (F a).re := by
  have hd (t : ℝ) := (hF t).hasDerivAt.real_of_complex (z := t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun x => (F (x:ℂ)).re)
    (fun x => (deriv F (x:ℂ)).re) hab (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => hd x)
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((h t ht).trans_eq he)

theorem prod_bound {l : ℕ} {r : ℝ} (a : Fin l → ℂ) (z : ℂ) (ha : ∀ i, ‖a i‖ ≤ r) :
    ‖∏ i, (z - a i)‖ ≤ (‖z‖ + r)^l := by
  rw [norm_prod, ← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
    (norm_sub_le _ _).trans (add_le_add_right (ha i) _)

theorem pow_exp {w b : ℝ} (hw : 0 ≤ w) (hb : w ≤ 1+b) (n : ℕ) :
    w^n ≤ exp (n*b) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ hw (by linarith [add_one_le_exp b]) n

namespace Trial

variable {C : Trial} {x : Input} {N : ℕ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)

theorem rescale_diff (C : Trial) (x : Input) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (C.rescale x g) := by unfold rescale; fun_prop

theorem rescale_deriv (C : Trial) (x : Input) {g : ℂ → ℂ} (hg : Differentiable ℂ g) (v : ℂ) :
    deriv (C.rescale x g) v = deriv g (C.X * v) * C.X / C.K x := by
  have hh := (((hg (C.X * v)).hasDerivAt.comp v ((hasDerivAt_id' v).const_mul C.X)).div_const
    (C.K x)).deriv
  rw [mul_one] at hh
  exact hh

include h hd hx

theorem Placed.peak_deriv (v : ℂ) :
    deriv (C.rescale x (C.Q x)) v = (∏ i, (v - C.shifts x i)) * (1-v)^C.m := by
  have hh := h.nz.1
  have hX := h.nz.2
  have eq (i : Fin (C.count x)) : C.X * v - C.prior x i = C.X * (v - C.shifts x i) := by
    rw [shifts, mul_sub, mul_div_cancel₀ _ hX]
  have prod : (∏ i, (C.X * v - C.prior x i)) = C.X^(C.count x) * ∏ i, (v - C.shifts x i) := by
    simp_rw [eq, Finset.prod_mul_distrib, Fin.prod_const]
  have pp : (∏ i, (C.X * v - C.prior x i)) = (∏ i, (C.X*v - x.roots i)) * (C.X*v - C.h)^C.p := by
    unfold prior count
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.prod_const]
  rw [pp] at prod
  rw [C.rescale_deriv x (C.polynomial x).1, (C.polynomial x).2.2, div_eq_iff (h.K_ne hd hx)]
  unfold Q' K Input.P' Factor.val left right
  rw [mul_div_cancel_left₀ _ hX, show 1 - C.X * v / C.h = (-1 / C.h) * (C.X * v - C.h) by
    field_simp; ring, mul_pow, pow_succ]
  linear_combination (norm := ring) C.rot * x.d * x.a * (-1/C.h)^C.p * C.X * (1-v)^C.m * prod

theorem Placed.peak_bound (z : ℂ) : ‖deriv (C.rescale x (C.Q x)) z‖ ≤
    (‖z‖ + 0.001)^(C.count x) * ‖1-z‖^C.m := by
  rw [h.peak_deriv hd hx, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (prod_bound _ _ (fun i =>
    (h.shifts_le hd hx i).trans (h.tiny hd).1)) (by positivity)

theorem Placed.peak_radial {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ‖deriv (C.rescale x (C.Q x)) v‖ ≤ (v + 0.001)^(C.count x) := by
  apply le_trans (h.peak_bound hd hx _)
  rw [Complex.norm_real, norm_of_nonneg hv.1, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, norm_of_nonneg (sub_nonneg.mpr hv.2)]
  have := hv.1
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith [hv.2]) (by linarith))

theorem Placed.peak_positive {v : ℝ} (hv : v ∈ Icc (0.5:ℝ) 1) :
    0.5 * v^(C.count x) * (1-v)^C.m ≤ (deriv (C.rescale x (C.Q x)) v).re := by
  have hp : 0 < v := by linarith [hv.1]
  have hm : C.count x * (C.R / ‖C.X‖ / ‖(v : ℂ)‖) ≤ (0.01:ℝ) := by
    rw [Complex.norm_real, norm_of_nonneg hp.le, ← mul_div_assoc, div_le_iff₀ hp]
    linarith [(h.tiny hd).2, hv.1]
  have he := root_error (C.shifts x) (Complex.ofReal_ne_zero.mpr hp.ne')
    (div_nonneg (zero_lt_one.trans h.one).le (norm_nonneg _)) (h.shifts_le hd hx) hm (by norm_num)
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.div_ofReal_re] at hh
  rw [h.peak_deriv hd hx, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.mul_re]; simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hp _)).mp (by linarith))
    (pow_nonneg (sub_nonneg.mpr hv.2) _)

theorem Placed.peak_height {v : ℝ} (hv : v ∈ Ioo (0.9:ℝ) 0.91) :
    exp (-0.2 * C.p) ≤ (deriv (C.rescale x (C.Q x)) v).re := by
  have h1 : exp (-0.13) ≤ v := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    nlinarith [hv.1, add_one_le_exp 0.13]
  have h2 : exp (-12) ≤ 1-v := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    nlinarith [hv.2, add_one_le_exp 12]
  have h3 : exp (-1) ≤ 0.5 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp 1]
  refine le_trans ?_ (h.peak_positive hd hx (v := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  calc
    _ ≤ exp (-1 + C.count x * (-0.13) + C.m * (-12)) :=
      exp_le_exp.mpr (by linarith [(h.count_bounds hd).2, C.m_bounds.2, h.p_big hd])
    _ ≤ _ := by
      rw [exp_add, exp_add, exp_natCast_mul, exp_natCast_mul]
      have := (exp_pos _).trans_le h1
      gcongr

theorem Placed.peak_real : exp (-0.25 * C.p) ≤ (C.Y x / C.K x).re ∧
    ‖C.Y x / C.K x‖ ≤ exp (2 * C.p) := by
  let F := C.rescale x (C.Q x)
  have hf : Differentiable ℂ F := C.rescale_diff x (C.polynomial x).1
  have h0 : F 0 = 0 := by simp [F, rescale, (C.polynomial x).2.1]
  have he : F 1 = C.Y x / C.K x := by simp [F, rescale, Y]
  rw [← he]
  have upper (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : ‖F r‖ ≤ exp (C.count x * (r - 0.999)) := by
    have hh := along hf (M := exp (C.count x * (r - 0.999))) hr (fun t ht =>
      (h.peak_radial hd hx ⟨ht.1, ht.2.trans hr'⟩).trans
        (pow_exp (by linarith [ht.1]) (by linarith [ht.2]) _))
    rw [Complex.ofReal_zero, h0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right (exp_pos _).le hr')
  constructor
  · have hr {a b : ℝ} (ha : 0.5 ≤ a) (hab : a < b) (hb : b ≤ 1) : (F a).re ≤ (F b).re := by
      have hh := rise hf (M := 0) hab (fun t ht => le_trans
        (by have := ha.trans ht.1.le; have := sub_nonneg.mpr (ht.2.le.trans hb); positivity)
        (h.peak_positive hd hx ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩))
      linarith
    have h1 := hr (a := 0.5) (b := 0.9) le_rfl (by norm_num) (by norm_num)
    have h2 := rise hf (M := exp (-0.2 * C.p)) (by norm_num : (0.9:ℝ) < 0.91)
      (fun _ hv => h.peak_height hd hx hv)
    have h3 := hr (a := 0.91) (b := 1) (by norm_num) (by norm_num) le_rfl
    rw [Complex.ofReal_one] at h3
    have small := (upper 0.5 (by norm_num) (by norm_num)).trans (exp_le_exp.mpr
      (show (C.count x : ℝ) * (0.5 - 0.999) ≤ -0.25 * C.p by linarith [(h.count_bounds hd).1, h.p_big hd]))
    have gap := exp_margin (a := -0.25 * C.p) (b := -0.2 * C.p) (by norm_num : (0:ℝ) < 200)
      (by linarith [h.p_big hd])
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans small)).1]
  · have hh := upper 1 zero_le_one le_rfl
    rw [Complex.ofReal_one] at hh
    exact hh.trans (exp_le_exp.mpr (by linarith [(h.count_bounds hd).2, h.p_big hd]))

theorem Placed.peak_size : exp (-0.25 * C.p) ≤ ‖C.Y x / C.K x‖ ∧
    ‖C.Y x / C.K x‖ ≤ exp (2 * C.p) := by
  obtain ⟨hl, hu⟩ := h.peak_real hd hx
  exact ⟨hl.trans (Complex.re_le_norm _), hu⟩

end Trial
end Baker

#print axioms Baker.Trial.Placed.peak_size
