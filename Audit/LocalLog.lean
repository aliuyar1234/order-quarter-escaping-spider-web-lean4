module

public import Audit.Sector
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Quantitative version of the local logarithmic chart. The logarithm of
the relative error is small on a strip larger by one unit, so Cauchy's
estimate controls chords of arbitrarily small length. -/

@[expose] public noncomputable section

open Real Set Metric
open scoped unitInterval

namespace Baker

theorem distinct_logs {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {Z : T → ℂ} (hz : Continuous Z) (s t : T)
    (he : ∀ v, Complex.exp (Z v) = Complex.exp (Z s)) : Z t = Z s := by
  have close (v : T) (hv : ‖Z v - Z s‖ ≤ 1) : Z v = Z s := by
    have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hv)
    apply sub_eq_zero.mp
    rw [← Complex.log_exp (x := Z v - Z s) (by linarith [two_le_pi]) (by linarith [two_le_pi]),
      Complex.exp_sub, he v, div_self (Complex.exp_ne_zero _), Complex.log_one]
  apply close
  by_contra! ht
  obtain ⟨v, hv⟩ := intermediate_value_univ s t (hz.sub (continuous_const (y := Z s))).norm
    (show (1:ℝ) ∈ Icc ‖Z s - Z s‖ ‖Z t - Z s‖ from ⟨by simp, ht.le⟩)
  change ‖Z v - Z s‖ = 1 at hv
  simp [close v hv.le] at hv

theorem strip_lipschitz {F : ℂ → ℂ} {l r b : ℝ}
    (hf : ∀ z, l-1 ≤ z.re → z.re ≤ r+1 → DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ b)
    {z w : ℂ} (hz : z.re ∈ Icc l r) (hw : w.re ∈ Icc l r) :
    ‖F z - F w‖ ≤ b * ‖z-w‖ := by
  have hc := (convex_halfSpace_re_ge l).inter (convex_halfSpace_re_le r)
  apply hc.norm_image_sub_le_of_norm_deriv_le _ _ hw hz
  · rintro z ⟨hl, hr⟩
    exact (hf z ((sub_le_self _ zero_le_one).trans hl) (hr.trans (le_add_of_nonneg_right zero_le_one))).1
  rintro x ⟨hl, hr⟩
  change l ≤ x.re at hl
  change x.re ≤ r at hr
  have h (z) (hz : z ∈ closedBall x 1) : DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ b := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
    rw [Complex.sub_re] at hh
    exact hf z (by linarith) (by linarith)
  have hd : DifferentiableOn ℂ F (closure (ball x 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact fun z hz => (h z hz).1.differentiableWithinAt
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
    (fun z hz => (h z (sphere_subset_closedBall hz)).2)

namespace Trial

def coord (C : Trial) (z : ℂ) := Complex.log (z/C.h)
def localErr (C : Trial) (x : Input) (g : ℂ → ℂ) (z : ℂ) :=
  Complex.log (g z / (C.rot * x.a * z^x.d))

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b z w : ℂ} {N : ℕ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d) (hi : C.Inner x g b)

include h

theorem Placed.coord_re (hz : z ≠ 0) : (C.coord z).re = log ‖z‖ - log C.R := by
  rw [coord, Complex.log_re, norm_div, log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr h.nz.1)]
  rfl

theorem Placed.coord_inv (hz : z ≠ 0) : C.h * Complex.exp (C.coord z) = z := by
  rw [coord, Complex.exp_log (div_ne_zero hz h.nz.1), mul_div_cancel₀ _ h.nz.1]

include hx hd hi

theorem Inner.local_chart (hn : z ≠ 0) (hl : x.L/2 ≤ log ‖z‖) (hu : log ‖z‖ ≤ 0.74 * log C.R) :
    DifferentiableAt ℂ (C.localErr x g) z ∧ ‖C.localErr x g z‖ ≤ 1 ∧
    Complex.exp (C.localErr x g z) = g z / (C.rot * x.a * z^x.d) := by
  have h₁ := (le_log_iff_exp_le (norm_pos_iff.mpr hn)).mp hl
  have h₂ : ‖z‖ ≤ C.R ^ (0.74:ℝ) := by
    rw [rpow_def_of_pos (zero_lt_one.trans h.one), ← log_le_iff_le_exp (norm_pos_iff.mpr hn)]
    linarith
  have hs : exp (-0.35*x.L) ≤ 1/2 := by
    rw [neg_mul]; exact (small_exp (by linarith [hd.big, hx.L_ge])).trans (by norm_num)
  have hc := log_near_one (hi.monomial h hx hd h₁ h₂) hs
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  unfold localErr
  exact ⟨((hi.entire z).div (d := fun z => C.rot*x.a*z^x.d) (by fun_prop) (mul_ne_zero (mul_ne_zero hr hx.nz)
    (pow_ne_zero _ hn))).clog hc.1, hc.2.trans (by linarith),
    Complex.exp_log (Complex.slitPlane_ne_zero hc.1)⟩

theorem Inner.local_size (hn : z ≠ 0) (hl : x.L ≤ log ‖z‖) (hu : log ‖z‖ ≤ 0.74 * log C.R)
    (hg : g z ≠ 0) : |log ‖g z‖ - (log ‖x.a‖ + x.d * log ‖z‖)| ≤ 1 := by
  have hc := hi.local_chart h hx hd hn (by linarith [hx.L_pos]) hu
  have he := (Complex.abs_re_le_norm _).trans hc.2.1
  rw [localErr, Complex.log_re, norm_div, norm_mul, norm_mul, C.unit, one_mul, norm_pow,
    log_div (norm_ne_zero_iff.mpr hg) (mul_ne_zero (norm_ne_zero_iff.mpr hx.nz)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))),
    log_mul (norm_ne_zero_iff.mpr hx.nz) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)), log_pow] at he
  exact he

theorem Inner.local_change (hz : z ≠ 0) (hw : w ≠ 0)
    (h₁ : log ‖z‖ ∈ Icc x.L (0.7395 * log C.R)) (h₂ : log ‖w‖ ∈ Icc x.L (0.7395 * log C.R)) :
    ‖C.localErr x g z - C.localErr x g w‖ ≤ ‖C.coord z - C.coord w‖ := by
  let F := fun Z => C.localErr x g (C.h * Complex.exp Z)
  let l := x.L - log C.R
  let r := 0.7395 * log C.R - log C.R
  have hh (Z : ℂ) (hl : l-1 ≤ Z.re) (hu : Z.re ≤ r+1) : DifferentiableAt ℂ F Z ∧ ‖F Z‖ ≤ 1 := by
    have he : log ‖C.h * Complex.exp Z‖ = log C.R + Z.re := by
      rw [norm_mul, Complex.norm_exp, log_mul (norm_ne_zero_iff.mpr h.nz.1) (exp_pos _).ne', log_exp]; rfl
    unfold l at hl; unfold r at hu
    have hc := hi.local_chart h hx hd (mul_ne_zero h.nz.1 (Complex.exp_ne_zero Z))
      (by rw [he]; linarith [hx.L_ge, hd.big]) (by rw [he]; linarith [h.r_large hd])
    exact ⟨hc.1.comp (g := C.localErr x g) (f := fun z => C.h * Complex.exp z) Z (by fun_prop), hc.2.1⟩
  have coord_in {a : ℂ} (ha : a ≠ 0) (hm : log ‖a‖ ∈ Icc x.L (0.7395*log C.R)) :
      (C.coord a).re ∈ Icc l r := by
    rw [h.coord_re ha]; exact ⟨sub_le_sub hm.1 le_rfl, sub_le_sub hm.2 le_rfl⟩
  have hr := strip_lipschitz hh (coord_in hz h₁) (coord_in hw h₂)
  simpa only [F, h.coord_inv hz, h.coord_inv hw, one_mul] using hr

end Trial
end Baker
