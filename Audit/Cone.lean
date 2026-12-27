module

public import Audit.Span
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Angles on logarithmic chords. The estimate for shift is relative
even at the left end of the infinite rectangle. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

theorem Expands.sub {F : ℂ → ℂ} {S T : Set ℂ} {A : ℝ} (h : Expands F S A)
    (hc : Convex ℝ T) (ht : T ⊆ S) : Expands F T A :=
  ⟨hc, h.pos, fun _ hv => h.diff _ (ht hv), fun _ hv => h.lower _ (ht hv)⟩

variable {Z : ℂ}

theorem shift_deriv (hi : |Z.im| ≤ 0.005) :
    HasDerivAt shift (Complex.exp Z/(1+Complex.exp Z)) Z :=
  ((Complex.hasDerivAt_exp Z).const_add (1:ℂ)).clog (fraction hi).1

theorem shift_im (hi : |Z.im| ≤ 0.005) : |(shift Z).im| ≤ 1.02*rho Z.re*|Z.im| := by
  let S := rect Z.re Z.re 0.005
  have h₁ : (Z.re:ℂ) ∈ S := ⟨⟨le_rfl, le_rfl⟩, by norm_num⟩
  have h₂ : Z ∈ S := ⟨⟨le_rfl, le_rfl⟩, hi⟩
  have hb (u : ℂ) (hu : u ∈ S) : ‖deriv shift u‖ ≤ 1.02*rho Z.re := by
    rw [(shift_deriv hu.2).deriv, le_antisymm hu.1.1 hu.1.2]
    have hh := norm_sub_norm_le (Complex.exp u/(1+Complex.exp u)) (rho u.re : ℂ)
    rw [Complex.norm_real, norm_of_nonneg (rho_range _).1.le] at hh
    linarith [(fraction hu.2).2.2]
  have hh := (Complex.abs_im_le_norm _).trans ((convex_rect Z.re Z.re 0.005).norm_image_sub_le_of_norm_deriv_le
    (fun v (hv : v ∈ S) => (shift_deriv hv.2).differentiableAt) hb h₁ h₂)
  have hr : (shift Z.re).im = 0 := by
    rw [shift, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by positivity), Complex.ofReal_im]
  have he : Z - (Z.re:ℂ) = Z.im*Complex.I := by linear_combination -(Complex.re_add_im Z)
  rwa [Complex.sub_im, hr, sub_zero, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at hh

theorem shift_cone (hi : |Z.im| ≤ 0.005) :
    |(shift Z).im| ≤ 0.01 ∧ |(shift Z).im| ≤ 0.01*(shift Z).re := by
  have hh := (shift_im hi).trans (mul_le_mul_of_nonneg_left hi
    (by have := (rho_range Z.re).1; positivity))
  refine ⟨by linarith [(rho_range Z.re).2], ?_⟩
  have hp := (Complex.abs_re_le_norm _).trans (exp_direction hi)
  rw [Complex.sub_re, Complex.ofReal_re] at hp
  have hl : 1+0.99*exp Z.re ≤ ‖1+Complex.exp Z‖ := by
    apply le_trans _ (Complex.re_le_norm _); rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp hp).1]
  have hu := log_le_sub_one_of_pos (by positivity : 0 < (1+0.99*exp Z.re)⁻¹)
  rw [log_inv] at hu
  have ht : 0.99 * rho Z.re ≤ 1 - (1+0.99*exp Z.re)⁻¹ := by
    rw [rho, ← mul_div_assoc, ← one_div, one_sub_div (by positivity : 1+0.99*exp Z.re ≠ 0),
      add_sub_cancel_left]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [exp_pos Z.re])
  unfold shift at hh ⊢
  rw [Complex.log_re]; linarith [log_le_log (by positivity) hl, (rho_range Z.re).1]

namespace Trial

theorem Pick.zero {x : Input} {C : Trial} {g : ℂ → ℂ} {s : ℂ} (h : C.Pick x g 0 s) : s = 0 :=
  (h.resolve_right (fun a => a.1 rfl)).2

theorem Pick.log {x : Input} {C : Trial} {g : ℂ → ℂ} {v s : ℂ}
    (h : C.Pick x g v s) (hv : v ≠ 0) : Complex.log s ∈ C.wing x ∧
    Complex.exp (Complex.log s) = s ∧ C.outward x g (Complex.log s) = C.baseLog x + Complex.log v := by
  obtain ⟨_, Z, hz, rfl, he⟩ := h.resolve_left (fun a => hv a.1)
  have hh := abs_le.mp hz.2
  rw [Complex.log_exp (by linarith [two_le_pi]) (by linarith [two_le_pi])]
  exact ⟨hz, rfl, he⟩

theorem Pick.cone {x : Input} {C : Trial} {g : ℂ → ℂ} {v s : ℂ} (h : C.Pick x g v s) :
    1+s ∈ Complex.slitPlane ∧ |(Complex.log (1+s)).im| ≤ 0.01 ∧
      |(Complex.log (1+s)).im| ≤ 0.01*(Complex.log (1+s)).re := by
  rcases h with ⟨_, rfl⟩ | ⟨_, Z, hz, rfl, _⟩
  · simp; norm_num
  exact ⟨(fraction hz.2).1, shift_cone hz.2⟩

end Trial
end Baker
