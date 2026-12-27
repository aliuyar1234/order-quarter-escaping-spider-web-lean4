module

public import Audit.Outward
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The unbounded end of the outward log rectangle corresponds to the
single endpoint X. The modulus bound is uniform up to this end. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Trial

variable {C : Trial} {x : Input} {N : ℕ} {Z b : ℂ} {g : ℂ → ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hp in
theorem Perturb.height {a z A : ℂ} {J : ℝ} (f : C.Field x a z A J) :
    |log ‖(g z - g a)/A‖ + log J| ≤ 10 := by
  have hs := Complex.slitPlane_ne_zero (log_near_one f.scale (by norm_num)).1
  have hq := left_ne_zero_of_mul (show C.Q' x z * (z-a) ≠ 0 by intro e; simp [e] at hs)
  have hn : z-a ≠ 0 := by intro e; simp [e] at hs
  have hb := norm_pos_iff.mp (by rw [hp.unit]; norm_num : 0 < ‖b‖)
  have hj := f.large
  have hj' : 0 < J := by linarith
  let L := C.tilt x a z
  let P := C.Q' x z*(z-a)
  let H := (g z - g a)/(b*P)*L
  have he := (hp.chord_estimate h f.good hq (sub_ne_zero.mp hn) f.start f.finish).1
  rw [chord_one, mul_assoc b] at he
  have h₁ : ‖H-1‖ ≤ 1/2 := he.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have h₂ : ‖L/J-1‖ ≤ 1/2 := by
    rw [div_sub_one (Complex.ofReal_ne_zero.mpr hj'.ne'), norm_div, Complex.norm_real,
      norm_of_nonneg hj'.le, div_le_iff₀ hj']; exact f.steer.trans (by linarith)
  have h₃ := log_near_one f.scale (by norm_num)
  have h₄ := log_near_one h₁ le_rfl
  have h₅ := log_near_one h₂ le_rfl
  have hP := Complex.slitPlane_ne_zero h₃.1
  change P/A ≠ 0 at hP
  have hh := Complex.slitPlane_ne_zero h₄.1
  have hl := Complex.slitPlane_ne_zero h₅.1
  have hpn : P ≠ 0 := mul_ne_zero hq hn
  have hln : L ≠ 0 := f.good.ne
  have ha : A ≠ 0 := by intro e; simp [e] at hs
  have ht : (g z-g a)/A * J = H*(P/A) / (L/J) * b := by unfold H; field_simp
  have hu : (g z-g a)/A ≠ 0 := left_ne_zero_of_mul
    (ht.symm ▸ mul_ne_zero (div_ne_zero (mul_ne_zero hh hP) hl) hb : (g z-g a)/A * J ≠ 0)
  rw [← log_mul (norm_ne_zero_iff.mpr hu) hj'.ne', ← norm_of_nonneg hj'.le, ← Complex.norm_real,
    ← norm_mul, ht, norm_mul, hp.unit, mul_one, norm_div, norm_mul, log_div
    (by exact mul_ne_zero (norm_ne_zero_iff.mpr hh) (norm_ne_zero_iff.mpr hP)) (norm_ne_zero_iff.mpr hl),
    log_mul (norm_ne_zero_iff.mpr hh) (norm_ne_zero_iff.mpr hP)]
  have h1 := (Complex.abs_re_le_norm _).trans h₃.2
  have h2 := (Complex.abs_re_le_norm _).trans h₄.2
  have h3 := (Complex.abs_re_le_norm _).trans h₅.2
  rw [Complex.log_re] at h1 h2 h3
  unfold P; rw [abs_le]; constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3]

def cap (C : Trial) (x : Input) := log (C.out x 0 0).B / 2
def wing (C : Trial) (x : Input) := {Z : ℂ | Z.re ≤ C.cap x ∧ |Z.im| ≤ 0.005}

include h hd ho

theorem Output.cap : 100 * log ‖C.Y x‖ ≤ C.cap x := by
  have hD : 1e11 ≤ (C.D x:ℝ) := by linarith [h.p_big hd, (h.degree_bounds hd).1]
  have hm : 100 ≤ (C.D x:ℝ) ^ (1/4:ℝ) := by
    rw [le_rpow_iff_log_le (by norm_num) (by linarith)]
    have ht : (100:ℝ)^4 ≤ C.D x := by linarith
    have hl := log_le_log (by norm_num : (0:ℝ) < 100^4) ht
    rw [log_pow, Nat.cast_ofNat] at hl; linarith
  change _ ≤ log (‖C.Y x‖ ^ exp (2*(C.D x:ℝ)^(1/4:ℝ))) / 2
  rw [log_rpow (zero_lt_one.trans ho.Y_large)]
  linarith [mul_le_mul_of_nonneg_right (show 200 ≤ exp (2*(C.D x:ℝ)^(1/4:ℝ)) by
    linarith [add_one_le_exp (2*(C.D x:ℝ)^(1/4:ℝ))]) (log_pos ho.Y_large).le]

theorem Placed.east_in (hz : Z ∈ C.wing x) : ‖C.east Z‖ < (C.out x 0 0).B := by
  have hb := zero_lt_one.trans_le (ho.Y_large.le.trans ho.B_large)
  have hc := ho.cap h hd
  have he := exp_le_exp.mpr hz.1
  have hp := norm_pos_iff.mpr h.nz.2
  have h1 : 1 ≤ exp (C.cap x) := one_le_exp_iff.mpr (by linarith [log_pos ho.Y_large])
  have ha : ‖1+Complex.exp Z‖ ≤ 2 * exp (C.cap x) := by
    apply (norm_add_le _ _).trans; rw [Complex.norm_exp, norm_one]; linarith
  rw [east, norm_mul]
  refine (mul_le_mul_of_nonneg_left ha hp.le).trans_lt ?_
  rw [← log_lt_log_iff (by positivity) hb, ← mul_assoc, log_mul (by positivity) (exp_pos _).ne', log_exp]
  have hu := log_le_log (show 0 < ‖C.X‖*2 by positivity) ((mul_comm _ _).trans_le (h.X_Y hd ho))
  unfold Trial.cap at *; linarith [log_pos ho.Y_large]

include hx hp

theorem Perturb.wing_info (hz : Z ∈ C.wing x) :
    C.LogInfo x (C.outward x g) (C.outward x (C.Q x)) Z C.X (C.east Z) (g (C.east Z) - g C.X)
      (C.K x) (C.eastPhase x Z) (C.charge x Z.re) := by
  have hw : HasDerivAt C.east (C.east Z - C.X) Z := by
    rw [east, mul_one_add, add_sub_cancel_left]
    exact ((Complex.hasDerivAt_exp Z).const_add (1:ℂ)).const_mul _
  have hd' : DifferentiableAt ℂ (C.eastPhase x) Z := by
    have h1 := ((differentiableAt_const (1:ℂ)).add (Complex.differentiableAt_exp (x := Z))).clog
      (fraction hz.2).1
    exact ((differentiableAt_id (𝕜 := ℂ)).const_mul _).add (h1.const_mul _)
  exact hp.log_info h hd (h.K_ne hd hx) hw hd' (h.east_field hd hx hz.2 ho (h.east_in hd ho hz).le)

theorem Perturb.wing_expands : Expands (C.outward x g) (C.wing x) (C.m/2) := by
  refine ⟨?_, by linarith [h.m_large hd], fun _ hz => (hp.wing_info h hd hx ho hz).diff, fun Z hz => ?_⟩
  · simp only [wing, abs_le, ofPred_and]
    exact (convex_halfSpace_re_le _).inter ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  apply le_trans _ (hp.wing_info h hd hx ho hz).lower
  unfold charge; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.count x)) (rho_range Z.re).1.le,
    h.m_large hd]

theorem Perturb.wing_size (hz : Z ∈ C.wing x) :
    |(C.outward x g Z).re - ((C.m:ℝ)+1)*Z.re - C.count x * log ‖1+Complex.exp Z‖| ≤ 2 * C.D x := by
  have hf := h.east_field hd hx hz.2 ho (h.east_in hd ho hz).le
  have he := hp.height h hf
  have hi := hp.wing_info h hd hx ho hz
  have hv := norm_ne_zero_iff.mpr hi.ne
  have hk := norm_ne_zero_iff.mpr (h.K_ne hd hx)
  rw [norm_div, norm_mul, Complex.norm_exp, log_div hv (by positivity), log_mul hk (exp_pos _).ne',
    log_exp, eastPhase, Complex.add_re] at he
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Nat.cast_add, Nat.cast_one, Complex.log_re, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, add_zero] at he
  have h1 : 1 ≤ C.charge x Z.re := by linarith [hf.large]
  have h2 : C.charge x Z.re ≤ C.D x := by
    rw [charge, D_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (C.count x)) (rho_range Z.re).2]
  rw [hi.real, abs_le]
  constructor <;> linarith [abs_le.mp he, log_nonneg h1, log_le_sub_one_of_pos (zero_lt_one.trans_le h1), hf.large]

end Baker.Trial
