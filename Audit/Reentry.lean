module

public import Audit.LocalLog

/-! A small endpoint of a lifted path has the expected logarithm, even
if the lift left the range of the monomial estimate and returned. -/

@[expose] public noncomputable section

open Real Set Metric
open scoped unitInterval

namespace Baker.Trial

def branch (C : Trial) (x : Input) (g : ℂ → ℂ) := Sheet.domain g C.h (4*C.R) (x.sector (g C.h))
def clear (C : Trial) (x : Input) (g : ℂ → ℂ) := ∀ z ∈ C.branch x g, z / C.h ∈ Complex.slitPlane
def level (C : Trial) (g : ℂ → ℂ) (z : ℂ) := Complex.log (g z / g C.h)

private theorem cone_back {Z W E : ℂ} {d : ℝ} (hd : 100 ≤ d)
    (he : W = d • Z + E) (hE : ‖E‖ ≤ ‖Z‖) (hw : |W.im| ≤ W.re) : |Z.im| ≤ 8 * Z.re := by
  rw [he, Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
    smul_eq_mul, smul_eq_mul] at hw
  have hc := hE.trans (Complex.norm_le_abs_re_add_abs_im Z)
  have h₁ := abs_sub_le (d * Z.im + E.im) 0 E.im
  rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < d)] at h₁
  have h₂ : d * (|Z.im| - Z.re) ≤ 2 * (|Z.re| + |Z.im|) := by
    linarith [Complex.abs_im_le_norm E, (abs_le.mp (Complex.abs_re_le_norm E)).2]
  by_contra! ht
  have hg : 0 ≤ |Z.im| - Z.re := by linarith [abs_nonneg Z.im]
  have hh := mul_le_mul_of_nonneg_right hd hg
  rcases le_total 0 Z.re with h | h
  · rw [abs_of_nonneg h] at h₂; linarith
  · rw [abs_of_nonpos h] at h₂; linarith [abs_nonneg Z.im]

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b z : ℂ} {N : ℕ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

theorem branch_mem (hz : z ∈ C.branch x g) : ‖z‖ < 4*C.R ∧ g z ∈ x.sector (g C.h) := by
  have he : z ∈ ball 0 (4*C.R) ∩ g ⁻¹' (x.sector (g C.h)) := connectedComponentIn_subset _ _ hz
  exact ⟨by simpa using he.1, he.2⟩

include h hd hx ho hp

theorem Perturb.branch_info (hz : z ∈ C.branch x g) :
    z ≠ 0 ∧ x.L ≤ log ‖z‖ ∧ g z ≠ 0 ∧ (C.level g z).re = log ‖g z‖ - log ‖g C.h‖ := by
  have hv := (hp.critical_log h hd hx ho).1
  have hg := (branch_mem hz).2
  have hy := hp.excludes h hd hx ho hg
  have h₁ : 0 < ‖x.y‖ := by linarith [hx.scale, hx.degree]
  have h₂ := (exp_pos _).trans (Input.sector_bounds hv hg).1
  exact ⟨norm_pos_iff.mp (h₁.trans hy), log_le_log h₁ hy.le, norm_pos_iff.mp h₂,
    by rw [level, Complex.log_re, norm_div, log_div h₂.ne' (norm_ne_zero_iff.mpr hv)]⟩

private theorem order_local {w : ℂ} (hz : z ∈ C.branch x g) (hw : w ∈ C.branch x g)
    (hl : log ‖z‖ ≤ 0.7393*log C.R) (hu : log ‖w‖ = 0.7395*log C.R) :
    (C.level g z).re < (C.level g w).re := by
  obtain ⟨hn, hb, hn', he⟩ := hp.branch_info h hd hx ho hz
  obtain ⟨hm, hc, hm', hf⟩ := hp.branch_info h hd hx ho hw
  have hi := hp.inner h hx hd ho
  have h₁ := hi.local_size h hx hd hn hb (by linarith [h.r_large hd]) hn'
  have h₂ := hi.local_size h hx hd hm hc (by linarith [h.r_large hd]) hm'
  have hh : x.d * (100:ℝ) ≤ x.d * (log ‖w‖ - log ‖z‖) :=
    mul_le_mul_of_nonneg_left (by linarith [h.r_large hd]) (by positivity)
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1, hd.big]

private theorem same_log (hc : C.clear x g) {ξ : I → ℂ} (hξ : Continuous ξ)
    (hm : ∀ s, ξ s ∈ C.branch x g) (hu : ∀ s, log ‖ξ s‖ ≤ 0.7395*log C.R) :
    C.level g (ξ 0) - C.level g (ξ 1) =
      (x.d:ℝ) • (C.coord (ξ 0) - C.coord (ξ 1)) +
      (C.localErr x g (ξ 0) - C.localErr x g (ξ 1)) := by
  have hA := hp.sheet h hd hx ho
  have hi := hp.inner h hx hd ho
  have hn (s) := hp.branch_info h hd hx ho (hm s)
  have hu' (s) := hi.local_chart h hx hd (hn s).1 (by linarith [(hn s).2.1, hx.L_pos])
    (by linarith [hu s, h.r_large hd])
  let Z := fun s => C.level g (ξ s) - (x.d:ℝ) • C.coord (ξ s) - C.localErr x g (ξ s)
  have hz : Continuous Z := by
    have hl : Continuous (fun s => C.level g (ξ s)) :=
      ((hp.entire.continuous.comp hξ).div_const _).clog (fun s => hA.slit _ (branch_mem (hm s)).2)
    have hq : Continuous (fun s => C.coord (ξ s)) := (hξ.div_const _).clog (fun s => hc _ (hm s))
    have he : Continuous (fun s => C.localErr x g (ξ s)) := continuous_iff_continuousAt.mpr
      (fun s => (hu' s).1.continuousAt.comp hξ.continuousAt)
    exact (hl.sub ((continuous_const (y := (x.d:ℝ))).smul hq)).sub he
  have hex (s) : Complex.exp (Z s) = C.rot * x.a * C.h^x.d / g C.h := by
    have hv := (hp.critical_log h hd hx ho).1
    have hnz := (hn s).1
    have hng := (hn s).2.2.1
    have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
    have hh := h.nz.1
    have ha := hx.nz
    rw [show Z s = _ from rfl, Complex.exp_sub, Complex.exp_sub, level, coord,
      Complex.exp_log (div_ne_zero hng hv), Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      Complex.exp_natCast_mul, Complex.exp_log (div_ne_zero hnz hh), (hu' s).2.2, div_pow]
    field_simp
  have he := distinct_logs hz 1 0 (fun s => by rw [hex, hex])
  unfold Z at he
  rw [smul_sub]; linear_combination he

theorem Perturb.reentry (hs : C.clear x g) {μ : I → ℂ} (hc : Continuous μ)
    (hm : ∀ t, μ t ∈ C.branch x g) (hn : ∀ t, (C.level g (μ t)).re < 0)
    (h₁ : log ‖μ 0‖ ≤ 0.7393*log C.R) (t : I) (h₂ : log ‖μ t‖ ≤ 0.7393*log C.R)
    (hw : |(C.level g (μ t) - C.level g (μ 0)).im| ≤ (C.level g (μ t) - C.level g (μ 0)).re) :
    |(C.coord (μ t) - C.coord (μ 0)).im| ≤ 8*(C.coord (μ t) - C.coord (μ 0)).re := by
  obtain ⟨ξ, hξ, e₀, e₁, hξ'⟩ := (hp.sheet h hd hx ho).chord hc hm hn t
  have hξm (s) := (hξ' s).1
  have hr := h.r_large hd
  have hu (s) : log ‖ξ s‖ ≤ 0.7395*log C.R := by
    by_contra! hgt
    have hl : Continuous (fun v => log ‖ξ v‖) := hξ.norm.log
      (fun s => norm_ne_zero_iff.mpr (hp.branch_info h hd hx ho (hξm s)).1)
    obtain ⟨v, hv⟩ := intermediate_value_univ 0 s hl (show 0.7395*log C.R ∈ _ from
      ⟨by rw [e₀]; linarith, hgt.le⟩)
    have hl₁ := order_local h hd hx ho hp (hm t) (hξm v) h₂ hv
    have hl₂ := order_local h hd hx ho hp (hm 0) (hξm v) h₁ hv
    have he := congrArg Complex.re (hξ' v).2
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at he
    unfold level at hl₁ hl₂
    rcases v.property.1.eq_or_lt with hz | ht
    · rw [← hz] at he; linarith
    linarith [mul_lt_mul_of_pos_left hl₂ ht,
      mul_le_mul_of_nonneg_left hl₁.le (sub_nonneg.mpr v.property.2)]
  have he := same_log h hd hx ho hp hs hξ hξm hu
  rw [e₀, e₁] at he
  have hi := hp.inner h hx hd ho
  have hlo (s) := hp.branch_info h hd hx ho (hm s)
  exact cone_back (by linarith [hd.big]) he (hi.local_change h hx hd (hlo t).1 (hlo 0).1
    ⟨(hlo t).2.1, by linarith⟩ ⟨(hlo 0).2.1, by linarith⟩) hw

end Baker.Trial

#print axioms Baker.Trial.Perturb.reentry
