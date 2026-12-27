module

public import Audit.Diameter

/-! Membership of the incoming inverse. First connect it along a short
arc, then follow the positive ray from the arc to h. -/

@[expose] public noncomputable section

open Real Set Metric

namespace Baker.Trial

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ} {s t : ℝ} {Z : ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

theorem along {l r : ℝ} {f : ℝ → ℂ} (hc : Continuous f)
    (hm : ∀ u ∈ Icc l r, ‖f u‖ < 4*C.R ∧ g (f u) ∈ x.sector (g C.h))
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (ha : f s ∈ C.branch x g) : f t ∈ C.branch x g := by
  unfold branch Sheet.domain at *
  rw [connectedComponentIn_eq ha]
  refine (isPreconnected_Icc.image _ hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f hs) ?_ (mem_image_of_mem f ht)
  rintro _ ⟨u, hu, rfl⟩; exact ⟨by simpa using (hm u hu).1, (hm u hu).2⟩

include h hd hx ho hp

theorem Perturb.neck_sector (hl : 4*x.L ≤ log C.R + Z.re) (hu : log C.R + Z.re ≤ 0.7393*log C.R)
    (ha : (x.d:ℝ)*|Z.im| ≤ 0.4) : ‖C.h * Complex.exp Z‖ ≤ C.R ∧
      g (C.h * Complex.exp Z) ∈ x.sector (g C.h) := by
  let z := C.h * Complex.exp Z
  have hn : z ≠ 0 := mul_ne_zero h.nz.1 (Complex.exp_ne_zero _)
  have hr := h.r_large hd
  have he : log ‖z‖ = log C.R + Z.re := by
    unfold z; rw [norm_mul, Complex.norm_exp, log_mul (norm_ne_zero_iff.mpr h.nz.1) (exp_pos _).ne', log_exp]; rfl
  have hlo : x.L ≤ log ‖z‖ := by linarith [hx.L_pos]
  have hhi : log ‖z‖ ≤ 0.74*log C.R := by linarith
  have hi := hp.inner h hx hd ho
  have hm := hi.monomial h hx hd (z := z) ((le_log_iff_exp_le (norm_pos_iff.mpr hn)).mp
    (by linarith [hx.L_pos])) (by rw [rpow_def_of_pos (zero_lt_one.trans h.one),
      ← log_le_iff_le_exp (norm_pos_iff.mpr hn)]; linarith)
  have hδ : exp (-0.35*x.L) ≤ 1/100 := by
    rw [neg_mul]; exact small_exp (by linarith [hx.L_ge, hd.big])
  have h₁ := log_near_one hm (by linarith)
  have hg := left_ne_zero_of_mul (show g z * (C.rot*x.a*z^x.d)⁻¹ ≠ 0 by
    rw [← div_eq_mul_inv]; exact Complex.slitPlane_ne_zero h₁.1)
  obtain ⟨hv, hv₁, _⟩ := hp.critical_log h hd hx ho
  have hb := abs_le.mp (hi.local_size h hx hd hn hlo hhi hg)
  have hh : |log ‖x.a‖| ≤ x.L := hx.lead
  have hh' : 1000*x.L ≤ log C.R := by unfold Input.L; linarith [h.r_big hd, hx.upper]
  have hr' := mul_le_mul_of_nonneg_right hd.one (log_pos h.one).le
  refine ⟨(log_le_log_iff (norm_pos_iff.mpr hn) (zero_lt_one.trans h.one)).mp (by linarith),
    Input.sector_of_log hv ?_ ?_ ?_⟩
  · apply (lt_log_iff_exp_lt (norm_pos_iff.mpr hg)).mp
    linarith [(abs_le.mp hh).1, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) x.d),
      congrArg ((x.d:ℝ) * ·) he, mul_le_mul_of_nonneg_right hd.one hx.L_pos.le, hx.L_ge, hd.big]
  · have lt : log ‖g z‖ < log ‖g C.h‖ := by
      linarith [(abs_le.mp hh).2, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) x.d),
        congrArg ((x.d:ℝ) * ·) he]
    have := (log_lt_log_iff (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hv)).mp lt
    exact this.trans (by linarith [norm_pos_iff.mpr hv])
  have h₂ := log_near_one (hp.critical_value h hd hx ho) (by linarith [narrow_small])
  let m := x.d * mass (x.d-1) C.p 1
  let W := (x.d:ℂ)*Z + C.localErr x g z - Complex.log (g C.h/C.V₀ x) - (log m:ℝ)
  have hi₁ : |(C.localErr x g z).im| ≤ 2/100 := (Complex.abs_im_le_norm _).trans
    (h₁.2.trans (by linarith))
  have hi₂ := (Complex.abs_im_le_norm _).trans h₂.2
  have hi₃ : |W.im| < 0.6 := by
    simp only [W, Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x.d), ← abs_mul] at ha
    rw [abs_lt]; constructor <;> linarith [abs_le.mp ha, abs_le.mp hi₁, abs_le.mp hi₂, narrow_small]
  have hm' : 0 < m := mul_pos (zero_lt_one.trans_le hd.one) (h.mass_pos hd)
  have hw : Complex.exp W = g z / g C.h := by
    have hmass := Complex.ofReal_ne_zero.mpr (h.mass_pos hd).ne'
    have hd' : (x.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx.big; omega)
    have hrot : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
    have h0 := h.nz.1
    have ha' := hx.nz
    unfold W
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_natCast_mul,
      localErr, Complex.exp_log (Complex.slitPlane_ne_zero h₁.1),
      Complex.exp_log (Complex.slitPlane_ne_zero h₂.1), ← Complex.ofReal_exp, exp_log hm',
      show m = _ from rfl, Complex.ofReal_mul, Complex.ofReal_natCast, V₀, basis]
    unfold z; rw [mul_pow]; field_simp
  change |(Complex.log (g z / g C.h)).im| < _
  rw [← hw, Complex.log_exp (by linarith [(abs_lt.mp hi₃).1, two_le_pi])
    (by linarith [(abs_lt.mp hi₃).2, two_le_pi])]
  exact hi₃

theorem Perturb.neck (hl : 4*x.L ≤ log C.R + Z.re) (hu : log C.R + Z.re ≤ 0.7393*log C.R)
    (ha : (x.d:ℝ)*|Z.im| ≤ 0.4) : C.h * Complex.exp Z ∈ C.branch x g := by
  let f := fun t : ℝ => C.h * (t:ℂ)
  let s := exp Z.re
  have hr := h.r_large hd
  have hs : s ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hcut : C.cut x ≤ s := by
    rw [cut, div_le_iff₀ (zero_lt_one.trans h.one), ← log_le_log_iff (exp_pos _)
      (mul_pos (exp_pos _) (zero_lt_one.trans h.one)), log_exp,
      log_mul (exp_pos _).ne' (zero_lt_one.trans h.one).ne', log_exp]
    linarith [hx.L_pos]
  have hv := (hp.critical_log h hd hx ho).1
  have h₀ : g (f s) ∈ x.sector (g C.h) := by
    have hh := hp.neck_sector h hd hx ho (Z := Z.re) (by simpa using hl) (by simpa using hu) (by norm_num)
    simpa only [f, s, Complex.ofReal_exp] using hh.2
  have h₁ : f 1 ∈ C.branch x g := by
    have hA := hp.sheet h hd hx ho
    simp only [f, Complex.ofReal_one, mul_one]
    exact mem_connectedComponentIn ⟨by simpa using hA.inside, hA.value⟩
  have hseg (t) (ht : t ∈ Icc s 1) : ‖f t‖ < 4*C.R ∧ g (f t) ∈ x.sector (g C.h) := by
    have ht' : t ∈ Icc (C.cut x) 4 := ⟨hcut.trans ht.1, by linarith [ht.2]⟩
    have h₂ := (hp.diameter h hd hx ho abs_one ht').2 s ⟨hcut, ht.1⟩
    have h₃ := (hp.diameter h hd hx ho abs_one (t := 1) ⟨h.cut_le hd hx, by norm_num⟩).2 t ⟨ht'.1, ht.2⟩
    simp only [Complex.ofReal_one, one_mul, mul_one] at h₂ h₃
    have hlow := (Input.sector_bounds hv h₀).1.trans_le h₂
    refine ⟨?_, Input.sector_of_log hv hlow (by unfold f; linarith [norm_pos_iff.mpr hv]) ?_⟩
    · unfold f; rw [norm_mul, Complex.norm_real, norm_of_nonneg (h.cut_pos.trans_le ht'.1).le]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans_lt (hp.sheet h hd hx ho).inside
    have he := hp.ray_angle h hd hx ho abs_one ht' (by simpa using norm_pos_iff.mp ((exp_pos _).trans hlow))
    simp only [Complex.ofReal_one, one_mul, level] at he
    exact he.trans_lt (by norm_num)
  have hh := along (show Continuous f by unfold f; fun_prop) hseg (right_mem_Icc.mpr hs)
    (left_mem_Icc.mpr hs) h₁
  let F := fun u : ℝ => C.h * Complex.exp (Z.re + (u*Z.im:ℝ) * Complex.I)
  have hf (u) (hu' : u ∈ Icc (0:ℝ) 1) : ‖F u‖ < 4*C.R ∧ g (F u) ∈ x.sector (g C.h) := by
    have hu'' : |u*Z.im| ≤ |Z.im| := by
      rw [abs_mul, abs_of_nonneg hu'.1]; exact mul_le_of_le_one_left (abs_nonneg _) hu'.2
    have h' := hp.neck_sector h hd hx ho (Z := Z.re + (u*Z.im:ℝ) * Complex.I)
      (by simpa using hl) (by simpa using hu)
      (by simpa using (mul_le_mul_of_nonneg_left hu'' (Nat.cast_nonneg (α := ℝ) x.d)).trans ha)
    exact ⟨h'.1.trans_lt (by linarith [h.one]), h'.2⟩
  have ho' : F 0 ∈ C.branch x g := by simpa [F, f, s, Complex.ofReal_exp] using hh
  have ht := along (show Continuous F by unfold F; fun_prop) hf (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ho'
  simpa [F, Complex.re_add_im] using ht

end Baker.Trial

#print axioms Baker.Trial.Perturb.neck
