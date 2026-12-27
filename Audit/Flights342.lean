module

public import Audit.Geometry342

/-! Uniform control along both monomial orbits. -/
@[expose] public noncomputable section

open Set Real Metric

namespace Baker.Web

structure Close (x : Input) (C : Trial) (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  zero : g 0 = 0
  err : ∀ z, ‖z‖ ≤ exp (0.65 * log C.R) → ∃ q : ℂ,
    ‖q - 1‖ ≤ exp (-0.07 * log C.R) ∧ deriv g z = x.P' z * q

variable {x : Input} {N : ℕ} {g : ℂ → ℂ} {C : Trial}
  (hx : x.Legal N) (hd : Large x.d) (h : C.Placed x) (hi : Close x C g)
include hx hd h hi

theorem Close.derivative {w : ℂ} (hw : exp (x.L/2) ≤ ‖w‖) (hh : ‖w‖ ≤ exp (0.65 * log C.R)) :
    ‖deriv g w / (x.a * (x.d * w^(x.d-1))) - 1‖ ≤ 10 * exp (-0.39 * x.L) := by
  have hn := norm_pos_iff.mp ((exp_pos _).trans_le hw)
  have hd' : 0 < (x.d : ℝ) := zero_lt_one.trans_le hd.one
  let e := exp (-0.39 * x.L)
  have he : e ≤ 1 := exp_le_one_iff.mpr (by linarith [hx.L_pos])
  have hmass : ((x.d - 1 : ℕ) : ℝ) * (exp (x.L/10) / ‖w‖) ≤ e := by
    apply le_trans (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le x.d 1))
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hw) (by positivity) (by positivity))
    unfold e
    rw [← log_le_iff_le_exp (by positivity), log_mul hd'.ne' (by positivity),
      log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
    have hh' := hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 1)
    rw [rpow_one] at hh'; linarith [hx.L_ge]
  have ho := root_error x.roots hn (exp_pos _).le hx.old hmass he
  obtain ⟨q,hq,heq⟩ := hi.err w hh
  have heq' : ‖q-1‖ ≤ e := hq.trans (exp_le_exp.mpr
    (by linarith [show x.L ≤ (x.d:ℝ)^2 from hx.upper,h.r_big hd, h.r_large hd]))
  have hprod := near_one ho heq' he
  have hdC : (x.d : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [heq, show x.P' w * q / (x.a * (x.d * w^(x.d-1))) =
    ((∏ i, (w - x.roots i)) / w^(x.d-1)) * q by
    unfold Input.P'; have := hx.nz; field_simp]
  exact hprod.trans (by change _ ≤ 10*e; linarith [show 0 < e from exp_pos _])

theorem Close.monomial {z : ℂ} (hz : exp (x.L/2) ≤ ‖z‖) (hu : ‖z‖ ≤ exp (0.65 * log C.R)) :
    ‖g z / (x.a * z^x.d) - 1‖ ≤ exp (-0.35 * x.L) := by
  have hn := norm_pos_iff.mp ((exp_pos _).trans_le hz)
  have hd' : 0 < x.d := by have := hx.big; omega
  apply le_trans (primitive_error hi.entire hi.zero hd' hx.nz hn
    (fun w hw => hi.derivative hx hd h (hz.trans_eq hw.symm) (hw.trans_le hu)))
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (exp_pos _).ne', log_exp]
  have hh := hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 1)
  rw [rpow_one] at hh
  linarith [hd.big, hx.L_ge, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

omit h hi hx in
theorem reserve : (x.d:ℝ)^(x.k+1) ≤ exp (2*(x.d:ℝ)^(0.90:ℝ)) := by
  have hp := zero_lt_one.trans_le hd.one
  rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_add,Nat.cast_one]
  linarith [(Input.Legal.k_range x hd).2, hd.logSpread (by norm_num : (1000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90), hd.logLo]

omit h hi hx in
theorem amplified {i : ℕ} (hi : i ≤ x.k + 1) :
    (x.d : ℝ)^i * epsilon x.d ≤ tube x.d / 100 := by
  apply le_trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ hd.one hi).trans (reserve hd)) (show 0 ≤ epsilon x.d from (exp_pos _).le))
  rw [epsilon, ← exp_add, le_div_iff₀ (by norm_num : (0:ℝ) < 100), mul_comm]
  apply exp_margin (by norm_num : (0:ℝ) < 100)
  linarith [hd.logLo, hd.logSpread (by norm_num : (1000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.95), hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.90:ℝ) + 0.01 ≤ 0.95), hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.94:ℝ) + 0.01 ≤ 0.95)]

omit hi h hx in
theorem tube_narrow : tube x.d ≤ narrow := by
  have h1 := hd.spread (by norm_num : (1000000:ℝ) ≤ 1000000)
    (by norm_num : (0.01:ℝ) + 0.01 ≤ 0.94)
  exact exp_le_exp.mpr (by linarith [hd.gap])

omit h hi in
theorem fly {w z v : ℂ} {a : ℝ} {n : ℕ}
    (hw : ‖w‖ = exp (0.60*x.L)) (hg : Close x (craft x w) g)
    (hv : ‖v‖ = exp (a*x.L))
    (ha : a = 1 ∧ n = x.k ∨ a = 0.60 ∧ n = x.k+1)
    (hz : ‖z/v - 1‖ ≤ 3 * epsilon x.d) :
    ‖g^[n] z / flight x v n - 1‖ ≤ narrow := by
  have hc := (position hx hd hw).1
  have hp : 0 < epsilon x.d := exp_pos _
  have hn : n ≤ x.k+1 := by rcases ha with h|h <;> omega
  have ht := Input.Legal.tube_small hd
  have he := Input.Legal.eps_tube hd
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; positivity)
  have he0 := hx.small_log hd (by norm_num : (0.1:ℝ) ≤ 0.35)
  have bound (i : ℕ) (hii : i ≤ n) : ∃ e : ℂ,
      ‖e‖ ≤ (8*(x.d:ℝ)^i-1)*epsilon x.d ∧ g^[i] z = flight x v i * Complex.exp e := by
    induction i with
    | zero =>
      obtain ⟨hl,hu⟩ := log_near_one hz (by linarith)
      refine ⟨Complex.log (z/v),by rw [pow_zero]; linarith,?_⟩
      rw [flight_zero,Complex.exp_log (Complex.slitPlane_ne_zero hl),mul_div_cancel₀ _ hv0]
      rfl
    | succ i ih =>
      have hit : i < n := hii
      obtain ⟨e,he',eq⟩ := ih hit.le
      have hb : ‖e‖ ≤ 1 := by linarith [amplified hd (hit.le.trans hn)]
      have hre := (abs_le.mp ((Complex.abs_re_le_norm e).trans hb))
      have hh := course hx hd (w := w) ha i hit
      have hu : ‖g^[i] z‖ = exp ((x.u i+(a-1)*x.base i)+e.re) := by
        rw [eq,norm_mul,flight_norm hx hv,Complex.norm_exp,← exp_add]
      have hlow : exp (x.L/2) ≤ ‖g^[i] z‖ := by
        rw [hu,exp_le_exp]; linarith [hh.1,hre.1,hx.L_ge,hd.big]
      have hhigh : ‖g^[i] z‖ ≤ exp (0.65*log (craft x w).R) := by
        rw [hu,exp_le_exp]; linarith [hh.2,hre.2,hc.r_large hd]
      let q := g (g^[i] z) / (x.a * (g^[i] z)^x.d)
      obtain ⟨hq,hqe⟩ := log_near_one (hg.monomial hx hd hc hlow hhigh) (by linarith)
      refine ⟨x.d * e + Complex.log q,?_,?_⟩
      · apply (norm_add_le _ _).trans
        rw [norm_mul,Complex.norm_natCast]
        unfold q
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (x.d:ℝ)),
          mul_le_mul_of_nonneg_right hd.big hp.le]
      have hnz := mul_ne_zero hx.nz (pow_ne_zero x.d (norm_pos_iff.mp ((exp_pos _).trans_le hlow)))
      rw [Function.iterate_succ_apply', flight_succ,Complex.exp_add,
        Complex.exp_log (Complex.slitPlane_ne_zero hq),Complex.exp_natCast_mul]
      rw [← mul_assoc, mul_assoc x.a, ← mul_pow, ← eq]
      exact (mul_div_cancel₀ _ hnz).symm
  obtain ⟨e,he',eq⟩ := bound n le_rfl
  have hb : ‖e‖ ≤ tube x.d / 2 := by linarith [amplified hd hn]
  have hvn : flight x v n ≠ 0 := norm_pos_iff.mp (by rw [flight_norm hx hv]; positivity)
  rw [eq,mul_div_cancel_left₀ _ hvn]
  exact (Complex.norm_exp_sub_one_le (hb.trans (by linarith))).trans (by linarith [tube_narrow hd])

end Baker.Web
#print axioms Baker.Web.fly
