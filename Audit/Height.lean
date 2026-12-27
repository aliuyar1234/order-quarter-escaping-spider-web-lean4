module

public import Audit.Cone
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Use -h as common origin in log coordinates. The phase added when
solving one regular equation is close to -dβ. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

theorem small_sheet {z : ℂ} (hi : |z.im| ≤ 3) : Complex.log (Complex.exp z) = z := by
  exact Complex.log_exp (by linarith [(abs_le.mp hi).1, pi_gt_three])
    (by linarith [(abs_le.mp hi).2, pi_gt_three])

theorem slit_of_angle {z : ℂ} (hz : z ≠ 0) (hi : |(Complex.log z).im| ≤ 3) : z ∈ Complex.slitPlane := by
  rw [Complex.log_im] at hi
  exact Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [(abs_le.mp hi).2, pi_gt_three], hz⟩

theorem cis_sub (a b : ℝ) : cis (a-b) = cis a / cis b := by
  rw [eq_div_iff (show cis b ≠ 0 from Complex.exp_ne_zero _), ← cis_add, sub_add_cancel]

theorem log_polar {z : ℂ} {a r : ℝ} (hr : 0 < r) (hz : z ≠ 0)
    (hi : |a+(Complex.log z).im| ≤ 3) :
    (Complex.log (cis a*z*r)).im = a+(Complex.log z).im := by
  have he : cis a*z = Complex.exp (a*Complex.I+Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log hz]; rfl
  have hh : ((a:ℂ)*Complex.I+Complex.log z).im = a+(Complex.log z).im := by simp
  rw [he, Complex.log_mul_ofReal r hr _ (Complex.exp_ne_zero _), small_sheet (by rwa [hh]),
    Complex.add_im, Complex.ofReal_im, zero_add, hh]

namespace Trial

def pole (C : Trial) (x : Input) := Complex.log (-C.h/C.basis x)
def loc (C : Trial) (z : ℂ) := Complex.log (z/(-C.h))
def roof (C : Trial) (x : Input) := (C.out x 0 0).B

variable {C : Trial} {x : Input} {N : ℕ} {z : ℂ} (h : C.Placed x) (hd : Large x.d)

include h

theorem Placed.unloc (hn : z ≠ 0) : C.west (C.loc z) = z := by
  rw [west, loc, Complex.exp_log (div_ne_zero hn (neg_ne_zero.mpr h.nz.1)),
    mul_div_cancel₀ _ (neg_ne_zero.mpr h.nz.1)]

theorem Placed.loc_re (hn : z ≠ 0) : (C.loc z).re = log ‖z‖ - log C.R := by
  have hh := h.west_log (C.loc z)
  rw [h.unloc hn] at hh; linarith

include hd in
theorem Placed.tiny_turn : (x.d:ℝ)*|C.t| ≤ 0.001 ∧ |C.t| ≤ 0.001 := by
  have hh := mul_le_mul_of_nonneg_left h.turn (Nat.cast_nonneg (α := ℝ) x.d)
  have hu : (x.d:ℝ)*|C.t| ≤ 0.001 := by
    apply hh.trans
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hd.one) _)]
    nlinarith [Input.k_lower hd, hd.big]
  exact ⟨hu, (le_mul_of_one_le_left (abs_nonneg _) hd.one).trans hu⟩

end Trial

namespace Family

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I)

include hd in
theorem beta_small : |x.β s| ≤ 0.001 ∧ x.d * x.β s = 0.6*(s:ℝ)-0.3 := by
  have hp := zero_lt_one.trans_le hd.one
  exact ⟨(x.β_bound s).trans ((div_le_iff₀ hp).mpr (by linarith [hd.big])), mul_div_cancel₀ _ hp.ne'⟩

include hx hd

theorem pole_angle : |((F.trial s).pole x).im - (0.3 - 0.6*(s:ℝ))| ≤ 0.002 ∧
    |((F.trial s).pole x).im| ≤ 0.31 := by
  let C := F.trial s
  have h := F.placed hx hd s
  have ht := abs_le.mp (h.tiny_turn hd).2
  obtain ⟨hb, he⟩ := beta_small hd s
  let a := x.β s - (C.t+x.d*x.β s)
  have ha : |a - (0.3 - 0.6*(s:ℝ))| ≤ 0.002 := by
    unfold a; rw [abs_le]; constructor <;> linarith [abs_le.mp hb]
  have hl : |a| ≤ 0.31 := abs_le.mpr ⟨by linarith [abs_le.mp ha, s.property.2],
    by linarith [abs_le.mp ha, s.property.1]⟩
  have hr := exp_pos F.r
  have hv := norm_pos_iff.mp (show 0 < ‖F.v‖ by rw [F.unit]; norm_num)
  have hp := zero_lt_one.trans_le hd.one
  have hn := norm_pos_iff.mpr hx.nz
  let r := exp F.r / (x.d*‖x.a‖*exp F.r^x.d)
  have heq : C.basis x = cis (C.t+x.d*x.β s) * F.v * (↑(x.d*‖x.a‖*exp F.r^x.d:ℝ):ℂ) := by
    rw [Trial.basis, show C.h = -(F.v * exp F.r)*cis (x.β s) by rfl, mul_pow, cis_pow,
      hx.even.neg_pow, mul_pow, cis_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, show C.rot = cis C.t by rfl]
    linear_combination (cis C.t*x.d*↑(exp F.r)^x.d*cis (x.d*x.β s))*F.axis
  have eq : -C.h/C.basis x = cis a*1*r := by
    rw [heq, show C.h = -(F.v * exp F.r)*cis (x.β s) by rfl, neg_mul, neg_neg, show a = _ from rfl,
      cis_sub, show r = _ from rfl, Complex.ofReal_div]
    have hc : cis (C.t+x.d*x.β s) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  change |(C.pole x).im - _| ≤ _ ∧ |(C.pole x).im| ≤ _
  rw [Trial.pole, eq, log_polar (by unfold r; positivity) one_ne_zero (by simp; linarith),
    Complex.log_one, Complex.zero_im, add_zero]
  exact ⟨ha, hl⟩

theorem X_angle : |((F.trial s).loc (F.trial s).X).im - x.φ| ≤ 0.01 := by
  let C := F.trial s
  let A := x.aim F.r F.v (x.β s)
  let a := C.t+x.φ-x.β s
  have h := F.placed hx hd s
  have hA : A ≠ 0 := F.scale.aim_ne hx hd F.active _ _
  have hv := norm_pos_iff.mp (show 0 < ‖F.v‖ by rw [F.unit]; norm_num)
  have hβ : cis (x.β s) ≠ 0 := Complex.exp_ne_zero _
  have hr := exp_pos F.r
  have he : C.X/(-C.h) = cis a*(C.X/A)*↑(‖A‖/exp F.r) := by
    rw [show C.h = -(F.v * exp F.r)*cis (x.β s) by rfl, neg_mul, neg_neg, show a = _ from rfl,
      cis_sub, cis_add, Complex.ofReal_div]
    have ha : A = cis C.t * F.v * cis x.φ * ‖A‖ := F.scale.aim_phase hx hd F.active F.unit F.axis _
    field_simp
    linear_combination C.X*ha
  have hi := (Complex.abs_im_le_norm _).trans (log_near_one (F.close s) (by linarith [narrow_small])).2
  change |(Complex.log (C.X/A)).im| ≤ _ at hi
  have hu : |a+(Complex.log (C.X/A)).im-x.φ| ≤ 0.01 := by
    unfold a; rw [abs_le]; constructor <;> linarith [abs_le.mp hi, abs_le.mp (h.tiny_turn hd).2,
      abs_le.mp (beta_small hd s).1, narrow_precise]
  have hf : |x.φ| ≤ 1 := by unfold Input.φ; split <;> norm_num
  change |(C.loc C.X).im - x.φ| ≤ _
  rw [Trial.loc, he, log_polar (by exact div_pos (norm_pos_iff.mpr hA) hr) (div_ne_zero h.nz.2 hA)
    (abs_le.mpr ⟨by linarith [abs_le.mp hu, abs_le.mp hf], by linarith [abs_le.mp hu, abs_le.mp hf]⟩)]
  exact hu

end Family
end Baker
