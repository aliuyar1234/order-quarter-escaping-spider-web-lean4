module

public import Audit.Monomial

/-! The first n iterates. The logarithmic estimate is uniform on a strip,
not just on the small entrance disk. This will also allow us to invert all
k initial iterates together in the return step. -/

@[expose] public noncomputable section

open Set Real Metric

namespace Baker

def eta (d : ℕ) := exp (-((d : ℝ) ^ (0.80 : ℝ)))
def tube (d : ℕ) := exp (-((d : ℝ) ^ (0.94 : ℝ)))

namespace Input.Legal

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)

include hd

theorem k_eta : 100 ≤ (x.d : ℝ)^x.k * eta x.d := by
  have hp := zero_lt_one.trans_le hd.one
  rw [eta, ← log_le_log_iff (by norm_num) (by positivity),
    log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp]
  linarith [hd.logLo, (k_range x hd).1, hd.logSpread (by norm_num : (1000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90), hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.80:ℝ) + 0.01 ≤ 0.90), log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem tube_small : tube x.d ≤ 1/100 := by
  apply small_exp
  linarith [hd.gap, rpow_le_rpow_of_exponent_le hd.one (by norm_num : (0.01:ℝ) ≤ 0.94)]

theorem eps_tube : epsilon x.d ≤ tube x.d := exp_le_exp.mpr
  (neg_le_neg (rpow_le_rpow_of_exponent_le hd.one (by norm_num)))

theorem eps_eta : epsilon x.d ≤ eta x.d := exp_le_exp.mpr
  (neg_le_neg (rpow_le_rpow_of_exponent_le hd.one (by norm_num)))

include hx

theorem small_log {a : ℝ} (ha : 0.1 ≤ a) : exp (-a * x.L) ≤ epsilon x.d / 10000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10000), mul_comm]
  apply exp_margin (by norm_num : (0:ℝ) < 10000)
  have h := hd.spread (by norm_num : (1000:ℝ) ≤ 1000000)
    (by norm_num : (0.95:ℝ) + 0.01 ≤ 1)
  rw [rpow_one] at h
  linarith [mul_le_mul_of_nonneg_right ha hx.L_pos.le, hx.L_ge, hd.big]

theorem amplified {i : ℕ} (hi : i ≤ x.n) :
    (x.d : ℝ)^i * epsilon x.d ≤ tube x.d / 100 := by
  apply le_trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ hd.one hi).trans (hx.reserve_n hd)) (show 0 ≤ epsilon x.d from (exp_pos _).le))
  rw [epsilon, ← exp_add, le_div_iff₀ (by norm_num : (0:ℝ) < 100), mul_comm]
  apply exp_margin (by norm_num : (0:ℝ) < 100)
  linarith [hd.logLo, hd.logSpread (by norm_num : (1000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.95), hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.90:ℝ) + 0.01 ≤ 0.95), hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.94:ℝ) + 0.01 ≤ 0.95)]

theorem errors {i : ℕ} (hi : i ≤ x.n) :
    (4 * (x.d : ℝ)^i - 1) * exp (-0.35*x.L) ≤ exp (-0.30*x.L) := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 4 * (x.d : ℝ)^i - 1 ≤ 4 * exp (2 * (x.d : ℝ) ^ (0.90 : ℝ)) by
      linarith [(pow_le_pow_right₀ hd.one hi).trans (hx.reserve_n hd)]) (exp_pos _).le)
  rw [mul_assoc, ← exp_add]
  apply exp_margin (by norm_num)
  have h := hd.spread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.90:ℝ) + 0.01 ≤ 1)
  rw [rpow_one] at h
  linarith [hx.L_ge, hd.big]

end Input.Legal

namespace Trial

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d) (hs : x.Scale (log C.R))
  (hi : C.Inner x g b)

include hx hi hd

theorem Inner.entrance_ne : C.entrance x b ≠ 0 := by
  have he : exp (-x.L) ≤ 1 / 100 := small_exp (by linarith [hd.big, hx.L_ge])
  have hn := Complex.slitPlane_ne_zero (log_near_one hi.rot (by linarith)).1
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  exact mul_ne_zero (mul_ne_zero hn hr) (norm_pos_iff.mp (by linarith [hx.degree, hx.scale]))

include h hs

theorem Inner.strip (v : ℂ) {i : ℕ} (ht : i ≤ x.n)
    (hl : -2 ≤ (x.d : ℝ)^i * v.re) (hu : (x.d : ℝ)^i * v.re ≤ 2 * log C.R) :
    ∃ e : ℂ, ‖e‖ ≤ (4 * (x.d : ℝ)^i - 1) * exp (-0.35 * x.L) ∧
      g^[i] (C.entrance x b * Complex.exp v) =
        x.model C.t i * Complex.exp ((x.d : ℂ)^i * v + e) := by
  have he := hx.small_log hd (by norm_num : (0.1:ℝ) ≤ 0.35)
  have hε := (Input.Legal.eps_tube hd).trans (Input.Legal.tube_small hd)
  have hR : 1000000 ≤ log C.R := hd.big.trans (hx.L_ge.trans
    ((hx.base_ge x.k).trans (hs.base_bounds hx hd).1))
  induction i with
  | zero =>
    have hrot := hi.rot.trans (exp_le_exp.mpr (by linarith [hx.L_pos] : -x.L ≤ -0.35 * x.L))
    obtain ⟨hn, hb⟩ := log_near_one hrot (by linarith)
    refine ⟨Complex.log b, by rw [pow_zero]; linarith [exp_pos (-0.35 * x.L)], ?_⟩
    rw [Function.iterate_zero_apply, Input.model, pow_zero, one_mul, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero hn)]
    change b * C.rot * x.y * _ = C.rot * x.y * _
    ring
  | succ i ih =>
    have ht' : i < x.n := ht
    rw [pow_succ', mul_assoc] at hl hu
    have hl' : -2 ≤ (x.d : ℝ)^i * v.re := by nlinarith [hd.one]
    have hu' : (x.d : ℝ)^i * v.re ≤ 0.01 * log C.R := by nlinarith [hd.big]
    obtain ⟨e, he', eq⟩ := ih ht'.le hl' (by linarith)
    let z := g^[i] (C.entrance x b * Complex.exp v)
    have hnorm : ‖z‖ = exp (x.u i + ((x.d : ℝ)^i * v.re + e.re)) := by
      unfold z
      rw [eq, norm_mul, Input.model_norm hx, Complex.norm_exp, ← exp_add, Complex.add_re,
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have he1 : |e.re| ≤ 1 := (Complex.abs_re_le_norm _).trans (he'.trans
      ((hx.errors hd ht'.le).trans (exp_le_one_iff.mpr (by linarith [hx.L_pos]))))
    have hlo : exp (x.L/2) ≤ ‖z‖ := by
      rw [hnorm, exp_le_exp]; linarith [hx.u_ge i, (abs_le.mp he1).1, hx.L_ge, hd.big]
    have hhi : ‖z‖ ≤ C.R ^ (0.74 : ℝ) := by
      rw [hnorm, rpow_def_of_pos (zero_lt_one.trans h.one), exp_le_exp]
      linarith [hs.before hx hd ht', (abs_le.mp he1).2]
    let w := g z / (C.rot * x.a * z^x.d)
    obtain ⟨hw, hw'⟩ := log_near_one (hi.monomial h hx hd hlo hhi) (by linarith)
    refine ⟨x.d * e + Complex.log w, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, pow_succ]
      change _ + ‖Complex.log (g z / _)‖ ≤ _
      linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) x.d),
        mul_le_mul_of_nonneg_right hd.big (exp_pos (-0.35*x.L)).le, exp_pos (-0.35*x.L)]
    have hz := norm_pos_iff.mp ((exp_pos _).trans_le hlo)
    have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
    have hdv : C.rot * x.a * z^x.d ≠ 0 := mul_ne_zero (mul_ne_zero hr hx.nz) (pow_ne_zero _ hz)
    rw [Function.iterate_succ_apply']
    calc
      _ = C.rot * x.a * z^x.d * Complex.exp (Complex.log w) := by
        rw [Complex.exp_log (Complex.slitPlane_ne_zero hw)]; exact (mul_div_cancel₀ _ hdv).symm
      _ = _ := by
        change z = _ at eq
        rw [eq, mul_pow, ← Complex.exp_natCast_mul, Input.model, pow_succ' (x.d : ℂ) i,
          mul_add, ← mul_assoc (x.d : ℂ)]
        conv_rhs => rw [← add_assoc, Complex.exp_add]
        change C.rot * x.a * _ * _ = C.rot * x.a * _ * _
        ring

theorem Inner.orbit {i : ℕ} (ht : i ≤ x.n) {z : ℂ} (hz : z ∈ disk (C.entrance x b) x.d) :
    ‖g^[i] z / x.model C.t i - 1‖ ≤ tube x.d ∧ ‖x.y‖ / 2 ≤ ‖g^[i] z‖ := by
  have he := hi.entrance_ne hx hd
  have hm : ‖z / C.entrance x b - 1‖ ≤ epsilon x.d := by
    rw [div_sub_one he, norm_div, div_le_iff₀ (norm_pos_iff.mpr he), mul_comm]
    rw [disk, mem_ball, dist_eq_norm] at hz
    exact hz.le
  let v := Complex.log (z / C.entrance x b)
  have hε := (Input.Legal.eps_tube hd).trans (Input.Legal.tube_small hd)
  obtain ⟨hn, hv⟩ := log_near_one hm (by linarith)
  have hv' : ‖(x.d : ℂ)^i * v‖ ≤ tube x.d / 50 := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (x.d : ℝ)^i), hx.amplified hd ht]
  have hr := (Complex.abs_re_le_norm _).trans hv'
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hr
  have hR := (hx.base_ge x.k).trans (hs.base_bounds hx hd).1
  have hsmall := Input.Legal.tube_small hd
  obtain ⟨e, he', eq⟩ := hi.strip h hx hd hs v ht (by linarith [(abs_le.mp hr).1])
    (by linarith [(abs_le.mp hr).2, hx.L_ge, hd.big])
  rw [show C.entrance x b * Complex.exp v = z by
    rw [show Complex.exp v = _ from Complex.exp_log (Complex.slitPlane_ne_zero hn), mul_div_cancel₀ _ he]] at eq
  have het := he'.trans ((hx.errors hd ht).trans (hx.small_log hd (by norm_num)))
  have hb : ‖(x.d : ℂ)^i * v + e‖ ≤ tube x.d / 2 :=
    (norm_add_le _ _).trans (by linarith [Input.Legal.eps_tube hd, norm_nonneg e])
  have hrel : ‖g^[i] z / x.model C.t i - 1‖ ≤ tube x.d := by
    rw [eq, mul_div_cancel_left₀ _ (Input.model_ne hx _ _)]
    exact (Complex.norm_exp_sub_one_le (hb.trans (by linarith))).trans (by linarith)
  refine ⟨hrel, ?_⟩
  have hge : ‖x.y‖ ≤ ‖x.model C.t i‖ := by
    rw [Input.model_norm hx, ← log_le_iff_le_exp (by linarith [hx.scale, hx.degree])]
    exact hx.u_ge i
  have hh := norm_sub_norm_le (1:ℂ) (g^[i] z / x.model C.t i)
  rw [norm_sub_rev, norm_one, norm_div] at hh
  have hl : 1/2 ≤ ‖g^[i] z‖ / ‖x.model C.t i‖ := by linarith
  linarith [(le_div_iff₀ (norm_pos_iff.mpr (Input.model_ne hx _ _))).mp hl]

end Trial
end Baker

#print axioms Baker.Trial.Inner.strip
#print axioms Baker.Trial.Inner.orbit
