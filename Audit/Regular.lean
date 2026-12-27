module

public import Audit.Lanes
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Construct the actual logarithms, derive expansion, and solve the
regular inverse equation at any target between the two end circles. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Trial

structure LogInfo (C : Trial) (x : Input) (F R : ℂ → ℂ) (Z a z u A P : ℂ) (J : ℝ) : Prop where
  res : Residue (u/A/Complex.exp P)
  ne : u ≠ 0
  exp : Complex.exp (F Z) = u/A
  real : (F Z).re = log ‖u‖ - log ‖A‖
  diff : DifferentiableAt ℂ F Z
  lower : 0.9*J ≤ (deriv F Z).re
  angle : |(deriv F Z).im| ≤ 0.05*(deriv F Z).re
  approx : ‖deriv F Z - C.tilt x a z‖ ≤ 10000000
  error : ‖F Z - R Z‖ ≤ 200*(C.out x 0 0).σ

variable {C : Trial} {x : Input} {N : ℕ} {Z b : ℂ} {g : ℂ → ℂ} {B : ℝ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (hp : C.Perturb x g b) (hc : C.Corridor x B)

include h hd hp

theorem Perturb.log_info {P z : ℂ → ℂ} {a A : ℂ} {J : ℝ}
    (ha : A ≠ 0) (hz : HasDerivAt z (z Z-a) Z) (hP : DifferentiableAt ℂ P Z)
    (f : C.Field x a (z Z) (A * Complex.exp (P Z)) J) :
    C.LogInfo x (chart (fun v => (g (z v) - g a)/A) P)
      (chart (fun v => (C.Q x (z v)-C.Q x a)/A) P) Z a (z Z) (g (z Z) - g a) A (P Z) J := by
  obtain ⟨hr, hh, he⟩ := hp.field_estimate h hd f
  have hQ := (Perturb.field_estimate h hd (h.fits 0 0) f).1
  rw [div_mul_eq_div_div] at hr hQ
  have hn : g (z Z)-g a ≠ 0 := by
    intro e; have hi := Complex.slitPlane_ne_zero hr.slit; simp [e] at hi
  have hf := (((hp.entire (z Z)).hasDerivAt.comp _ hz).sub_const (g a)).div_const A
  obtain ⟨hd', he'⟩ := chart_deriv (F := fun v => (g (z v)-g a)/A) hf hP hr.slit
  rw [div_div_div_cancel_right₀ ha] at hd'
  rw [← hd'.deriv] at hh
  have ht := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh f.steer)
  have h1 := (Complex.abs_re_le_norm _).trans ht
  have h2 := (Complex.abs_im_le_norm _).trans ht
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  refine ⟨hr, hn, he', ?_, hd'.differentiableAt, by linarith [(abs_le.mp h1).1, f.large],
    by linarith [(abs_le.mp h1).1, f.large], hh, ?_⟩
  · have ht' := congrArg (fun u => log ‖u‖) he'
    simpa only [Complex.norm_exp, log_exp, norm_div, log_div (norm_ne_zero_iff.mpr hn)
      (norm_ne_zero_iff.mpr ha)] using ht'
  rw [chart, chart, add_sub_add_left_eq_sub, show (200:ℝ) * _ = 2*(100*(C.out x 0 0).σ) by ring]
  exact hr.compare hQ (by rwa [div_div_div_cancel_right₀ (Complex.exp_ne_zero _),
    div_div_div_cancel_right₀ ha]) (by linarith [sigma_small (C := C) hd])

include hx hc

theorem Corridor.info (hz : Z ∈ C.lane x B) :
    C.LogInfo x (C.regular x g) (C.regular x (C.Q x)) Z 0 (C.west Z) (g (C.west Z)) (C.basis x)
      (C.westPhase x Z) (C.weight x Z.re) := by
  have hw : HasDerivAt C.west (C.west Z - 0) Z := by
    rw [sub_zero]; exact (Complex.hasDerivAt_exp Z).const_mul _
  have hd' : DifferentiableAt ℂ (C.westPhase x) Z := by
    unfold westPhase
    have h1 := ((differentiableAt_const (1:ℂ)).add (Complex.differentiableAt_exp (x := Z))).clog
      (fraction hz.2).1
    have h2 := ((differentiableAt_const (1:ℂ)).sub (hw.differentiableAt.div_const C.X)).clog (hc.sep _ hz).2
    exact (((differentiableAt_id (𝕜 := ℂ)).const_mul (x.d:ℂ)).add (h1.const_mul _)).add (h2.const_mul _)
  simpa only [regular, hp.zero, (C.polynomial x).2.1, sub_zero] using
    hp.log_info h hd (h.basis_ne hd hx) hw hd' (hc.field h hd hx hz)

theorem Corridor.expands : Expands (C.regular x g) (C.lane x B) (x.d/2) := by
  refine ⟨convex_rect _ _ _, by linarith [hd.big], fun _ hz => (hc.info h hd hx hp hz).diff, fun Z hz => ?_⟩
  apply le_trans _ (hc.info h hd hx hp hz).lower
  unfold weight; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C.p) (rho_range Z.re).1.le, hd.big]

omit hd hx hc hp in
theorem Placed.west_angle (Z : ℂ) : |(Complex.log (1-C.west Z/C.X)).im| ≤ 20*rho Z.re := by
  by_cases hh : 0.5 ≤ exp Z.re
  · have hl : 0.3 ≤ rho Z.re := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [Complex.log_im]; linarith [Complex.abs_arg_le_pi (1-C.west Z/C.X), pi_le_four]
  have hl : ‖1-C.west Z/C.X-1‖ ≤ exp Z.re := by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_div, C.west_norm,
      div_le_iff₀ (norm_pos_iff.mpr h.nz.2), mul_comm]
    exact mul_le_mul_of_nonneg_left h.distant (exp_pos _).le
  refine (Complex.abs_im_le_norm _).trans ((log_near_one hl (by linarith)).2.trans ?_)
  rw [rho, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [exp_pos Z.re]

theorem Corridor.solve (ho : C.Output x) {w : ℂ} (hl : 2*x.d*x.L ≤ w.re + log ‖C.basis x‖)
    (hu : ∀ Z ∈ C.lane x B, ‖C.west Z‖ = B → w.re + log ‖C.basis x‖ ≤ log ‖g (C.west Z)‖)
    (hi : |w.im| ≤ 2) : ∃ Z ∈ C.lane x B, C.regular x g Z = w := by
  have hb := (exp_pos _).trans_le hc.low
  apply solve_rect (hc.expands h hd hx hp)
    (by linarith [(le_log_iff_exp_le hb).mpr hc.low]) (by norm_num)
  · intro Z hz he
    have hZ := hc.info h hd hx hp hz
    rw [hZ.real]
    have hy : 1 ≤ ‖x.y‖ := by linarith [hx.scale, hx.degree]
    have hw : ‖C.west Z‖ ≤ ‖x.y‖ := (log_le_log_iff (norm_pos_iff.mpr (h.west_ne _))
      (zero_lt_one.trans_le hy)).mp (by rw [h.west_log, he, Input.L]; linarith)
    have hh := log_le_log (norm_pos_iff.mpr hZ.ne) (hx.bound (hp.previous h hd hx ho) le_rfl
      (self_le_rpow_of_one_le hy hx.target_lo.le) _ hw)
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at hh
    unfold Input.L at hl; linarith
  · intro Z hz he
    have hn : ‖C.west Z‖ = B := log_injOn_pos.eq_iff (norm_pos_iff.mpr (h.west_ne _)) hb |>.mp
      (by rw [h.west_log, he]; ring)
    rw [(hc.info h hd hx hp hz).real]; linarith [hu Z hz hn]
  intro t ht
  have hz : (t:ℂ) ∈ C.lane x B := ⟨ht, by norm_num⟩
  have he := (hc.info h hd hx hp hz).res.angle
  have hm := h.west_angle t
  have hr : (Complex.log (1+Complex.exp t)).im = 0 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by positivity), Complex.ofReal_im]
  have hl' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) C.m)
  have ht' := (rho_range t).1
  refine ⟨0.9*C.weight x t, ?_, by unfold weight; have := hd.one; positivity, fun v hv hv' => ?_⟩
  · simp only [regular, chart, Complex.add_im, westPhase, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_im, hr, mul_zero, zero_mul, zero_add, add_zero] at he ⊢
    rw [Complex.ofReal_re] at hl'
    have hm' := mul_le_mul_of_nonneg_right C.m_bounds.2 ht'.le
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) C.m), ← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) C.m)] at hl'
    unfold weight; rw [abs_le]
    constructor <;> linarith [abs_le.mp hl', abs_le.mp hi, abs_le.mp he, hd.big,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) C.p) ht'.le]
  rw [← hv']; exact (hc.info h hd hx hp hv).lower

end Baker.Trial
