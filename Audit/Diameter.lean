module

public import Audit.Ray

/-! The derivative, integrated along either half of the diameter, points
almost in the direction of the critical value. The cutoff is |y|/R. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

theorem Input.Legal.old_cost {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d) :
    x.d * (exp (x.L/10) / exp x.L) ≤ narrow/1000 := by
  apply le_trans _ (below_narrow (s := x.L/2) (by linarith [hx.L_ge, hd.trillion]))
  have hp := zero_lt_one.trans_le hd.one
  rw [← log_le_iff_le_exp (by positivity), log_mul hp.ne' (by positivity),
    log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
  have hh := hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 1)
  rw [rpow_one] at hh; linarith [hx.L_ge, hx.L_pos]

namespace Trial

def cut (C : Trial) (x : Input) := exp x.L / C.R
def ray (C : Trial) (x : Input) (g : ℂ → ℂ) (σ : ℝ) (v : ℂ) := C.profile x g (σ*v)

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ} {σ s t : ℝ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h in
theorem Placed.cut_pos : 0 < C.cut x := div_pos (exp_pos _) (zero_lt_one.trans h.one)

include h hd hx

theorem Placed.cut_le : C.cut x ≤ 1 := by
  rw [cut, div_le_one (zero_lt_one.trans h.one), ← le_log_iff_exp_le (zero_lt_one.trans h.one)]
  unfold Input.L; linarith [hx.upper, h.r_big hd, h.r_large hd]

include ho hp

private theorem ray_deriv (hs : |σ| = 1) (ht : t ∈ Icc (C.cut x) 4) :
    Pale (deriv (C.ray x g σ) t) := by
  have ht' := h.cut_pos.trans_le ht.1
  let v : ℂ := σ*(t:ℂ)
  have hv : ‖v‖ = t := by
    rw [show v = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs,
      Complex.norm_real, norm_of_nonneg ht'.le, one_mul]
  have hv' := norm_pos_iff.mp (hv.symm ▸ ht' : 0 < ‖v‖)
  obtain ⟨e, he, eq⟩ := hp.profile_estimate h hd hx ho (v := v) (by linarith [ht.2])
  have hr := zero_lt_one.trans h.one
  have h₁ (i) : ‖C.offsets x i‖ ≤ exp (x.L/10) / C.R := by
    rw [offsets, norm_div]; exact div_le_div_of_nonneg_right (hx.old i) hr.le
  have h₂ : (↑(x.d-1):ℝ) * (exp (x.L/10) / C.R / ‖v‖) ≤ narrow/1000 := by
    rw [hv]
    refine le_trans ?_ (hx.old_cost hd)
    refine mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) ?_ (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) h.cut_pos ht.1).trans_eq
      (div_div_div_cancel_right₀ hr.ne' _ _)
  have h₃ := root_error (C.offsets x) hv' (by positivity) h₁ h₂ (by linarith [narrow_small])
  let A := (1+e) * ((∏ i, (v - C.offsets x i)) / v^(x.d-1))
  have hA := near_one (show ‖1+e-1‖ ≤ narrow/50 by simpa using he) h₃ (by linarith [narrow_small])
  have hu : Pale A := (Pale.near (hA.trans (by linarith [narrow_precise]))).1
  have hf : HasDerivAt (C.ray x g σ) (deriv (C.profile x g) v * (σ:ℂ)) t := by
    have hσ : HasDerivAt (fun z : ℂ => (σ:ℂ)*z) (σ:ℂ) t := by
      simpa using (hasDerivAt_id' (t:ℂ)).const_mul (σ:ℂ)
    exact ((C.profile_diff x hp.entire v).hasDerivAt).comp _ hσ
  have hd' : x.d ≠ 0 := by have := hx.big; omega
  have hσ : (σ:ℂ)^x.d = 1 := by
    rw [← Complex.ofReal_pow, ← hx.even.pow_abs, hs, one_pow, Complex.ofReal_one]
  have hvσ : v^(x.d-1) * (σ:ℂ) = (t:ℂ)^(x.d-1) := by
    unfold v; rw [mul_pow, mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ x.d), hσ, one_mul]
  have hpos : 0 ≤ t^(x.d-1) * (1-σ*t)^C.p :=
    mul_nonneg (by positivity) ((even_two_mul _).pow_nonneg _)
  have hm := hu.scale hpos
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, ← hvσ] at hm
  rw [hf.deriv, eq]
  convert hm using 1
  change _ = A * (_ * (1-v)^C.p)
  unfold A; field_simp

private theorem ray_initial (hs : |σ| = 1) : Pale (C.ray x g σ (C.cut x)) := by
  let z := C.h * ((σ:ℂ) * (C.cut x:ℂ))
  have hn : ‖z‖ = exp x.L := by
    rw [show z = _ from rfl, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs,
      Complex.norm_real, norm_of_nonneg h.cut_pos.le, one_mul, cut]
    exact mul_div_cancel₀ _ (zero_lt_one.trans h.one).ne'
  have hu : exp x.L ≤ C.R ^ (0.74:ℝ) := by
    rw [rpow_def_of_pos (zero_lt_one.trans h.one), exp_le_exp, Input.L]
    linarith [hx.upper, h.r_big hd, h.r_large hd]
  have hi := (hp.inner h hx hd ho).monomial h hx hd (z := z)
    (by rw [hn, exp_le_exp]; linarith [hx.L_pos]) (hn.trans_le hu)
  have he : exp (-0.35*x.L) ≤ 1e-10 := by
    rw [neg_mul]; exact (below_narrow (by linarith [hx.L_ge, hd.trillion])).trans (by linarith [narrow_precise])
  have hh := (Pale.near (hi.trans he)).1.scale (show 0 ≤ (C.cut x)^x.d / (x.d:ℝ) by
    have := h.cut_pos; positivity)
  have hσ : (σ:ℂ)^x.d = 1 := by
    rw [← Complex.ofReal_pow, ← hx.even.pow_abs, hs, one_pow, Complex.ofReal_one]
  have hd' : (x.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx.big; omega)
  have hn' : (C.cut x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.cut_pos.ne'
  convert hh using 1
  rw [ray, profile, basis, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  unfold z; rw [mul_pow, mul_pow, hσ, one_mul]
  field_simp

theorem Perturb.diameter (hs : |σ| = 1) (ht : t ∈ Icc (C.cut x) 4) :
    Pale (C.ray x g σ t) ∧ ∀ s ∈ Icc (C.cut x) t,
      ‖g (C.h * ((σ:ℂ)*s))‖ ≤ ‖g (C.h * ((σ:ℂ)*t))‖ := by
  have hf : Differentiable ℂ (C.ray x g σ) :=
    (C.profile_diff x hp.entire).comp (by fun_prop : Differentiable ℂ (fun z => (σ:ℂ)*z))
  have hh {s : ℝ} (hs' : s ∈ Icc (C.cut x) 4) : Pale (C.ray x g σ s) := by
    have ha := Pale.increment hf (fun _ => ray_deriv h hd hx ho hp hs) le_rfl hs'.2 hs'.1
    simpa using ha.add (ray_initial h hd hx ho hp hs)
  refine ⟨hh ht, fun s hs' => ?_⟩
  have hm := (hh ⟨hs'.1, hs'.2.trans ht.2⟩).norm_mono
    (Pale.increment hf (fun _ => ray_deriv h hd hx ho hp hs) hs'.1 ht.2 hs'.2)
  rw [ray, ray, profile, profile, norm_div, norm_div,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr (h.basis_ne hd hx))] at hm
  exact hm

theorem Perturb.ray_angle (hs : |σ| = 1) (ht : t ∈ Icc (C.cut x) 4)
    (hn : g (C.h * ((σ:ℂ)*t)) ≠ 0) : |(C.level g (C.h * ((σ:ℂ)*t))).im| ≤ 1e-8 := by
  have ht' := (hp.diameter h hd hx ho hs ht).1
  have h₁ := (hp.diameter h hd hx ho (abs_one : |(1:ℝ)| = 1) (t := 1) ⟨h.cut_le hd hx, by norm_num⟩).1
  simp only [ray, profile, Complex.ofReal_one, mul_one] at h₁
  rw [ray, profile] at ht'
  have hb := h.basis_ne hd hx
  have hc := ht'.ratio h₁ (div_ne_zero hn hb) (div_ne_zero (hp.critical_log h hd hx ho).1 hb)
  rw [div_div_div_cancel_right₀ hb] at hc
  exact hc

end Trial
end Baker

#print axioms Baker.Trial.Perturb.diameter
