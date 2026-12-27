module

public import Audit.Path

/-! Alignment for every admissible g at the previously selected angle.
Use a reference crossing on the other side of the real axis. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

theorem eta_room {d : ℕ} (hd : Large d) : 3000*eta d ≤ tolerance d := by
  exact exp_margin (by norm_num) (by
    linarith [hd.spread (by norm_num : (10000:ℝ) ≤ 1000000)
      (by norm_num : (0.79:ℝ)+0.01 ≤ 0.80), one_le_rpow hd.one (by norm_num : (0:ℝ) ≤ 0.79)])

namespace Family

variable {x : Input} {N : ℕ} {b : ℂ} {g : ℂ → ℂ} {H : Set ℂ}
  (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I)
  (hp : (F.trial s).Perturb x g b) (hD : Large ((F.trial s).D x)) (hb : (F.trial s).Bracket x)

include hx hd hp hD hb

theorem aligned {Z v : ℂ} (hz : (F.trial s).Trail x g v x.q Z)
    (hl : (Z-(F.trial s).rise x g).re = 0) (hv : Directed ((F.trial s).D x) v) :
    ‖Complex.exp (Z-(F.trial s).rise x g)-1‖ ≤ tolerance ((F.trial s).D x) := by
  let C := F.trial s
  let W := Z-C.rise x g
  obtain ⟨u, U, hu, hi, hr, hW⟩ := hb W.im
  have hh := F.compare hx hd s hp hz hu hl hr hv hi
  have he : ‖W - (U-C.rise x (C.Q x)) - (Z-U)‖ ≤ 4*eta (C.D x) := by
    rw [show W - (U-C.rise x (C.Q x)) - (Z-U) = -(C.rise x g-C.rise x (C.Q x)) by unfold W; abel,
      norm_neg]
    exact (hp.drift (F.placed hx hd s) hd hx (F.output hx hd s)).trans
      (mul_le_mul_of_nonneg_left (Trial.sigma_eta hd) (by norm_num))
  have h₁ := hh.move (by norm_num) (by norm_num) he
  change W.re = 0 at hl
  rw [Slope, Complex.sub_re, hl, hr, sub_zero, abs_zero, mul_zero, zero_add, Complex.sub_im] at h₁
  have h₂ := Complex.norm_le_abs_re_add_abs_im W
  rw [hl, abs_zero] at h₂
  have h₃ := eta_room hD
  have h₄ : 2*‖W‖ ≤ tolerance (C.D x) := by linarith [hW.trans h₁, show 0 < eta (C.D x) from exp_pos _]
  exact (Complex.norm_exp_sub_one_le (by linarith [Trial.tolerance_small (C := C) hd])).trans h₄

theorem corridor_path {v : I → ℂ} (hH : g ⁻¹' H ⊆ H) (hv : (F.trial s).PathTo x g H v) :
    ∃ a W, (F.trial s).Entry x g a ∧ (F.trial s).Incoming x g H a W ∧
      ‖Complex.exp (W 1)-1‖ ≤ tolerance ((F.trial s).D x) := by
  let C := F.trial s
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  obtain ⟨Z, hz, ht⟩ := F.travel hx hd (s := fun _ : I => s) (g := fun _ => g)
    continuous_const (fun _ => hp) (fun _ hf => hp.entire.continuous.comp hf) hv.cont hv.slit hv.bound le_rfl
  have h₀ := ht 0
  rw [hv.start] at h₀
  obtain ⟨a, ha, he⟩ := F.bottom_entry hx hd s hp h₀
  let W := fun t => Z t-C.rise x g
  have hw : Continuous W := hz.sub continuous_const
  have hl := F.bottom_left hx hd s hp h₀
  obtain ⟨u, hu, hu'⟩ := halt (Complex.continuous_re.comp hw) hl
    (F.bottom_right hx hd s hp (ht 1) hv.finish).le
  have bound (t : I) : W (t*u) ∈ x.box (g C.h) := by
    refine F.bottom_box hx hd s hp (ht (t*u)) ?_
    rcases lt_or_eq_of_le (show t ≤ 1 from t.property.2) with hlt | rfl
    · exact (hu' t hlt).le
    rw [one_mul]; exact hu.le
  have expW (t) : Complex.exp (W t)*g C.h = C.west (Z t) := by
    rw [mul_comm, ← (hp.rise h hd hx ho).1, ← C.west_add]; unfold W; rw [add_sub_cancel]
  refine ⟨a, fun t => W (t*u), ha, ⟨hw.comp (continuous_id.mul continuous_const), ?_, ?_, hu',
    by rw [one_mul]; exact hu, ?_⟩, ?_⟩
  · rw [Trial.level, he, ← expW, zero_mul]
    exact (Input.box_log (hp.critical_log h hd hx ho).1 (F.bottom_box hx hd s hp h₀ hl.le)).symm
  · intro t
    refine ⟨bound t, ?_⟩
    rw [expW]
    apply back hH (x.q+1)
    rw [mem_preimage, (F.trail_forward hx hd s hp le_rfl (ht (t*u))).1]; exact hv.inside _
  · intro t
    unfold W; rw [zero_mul, sub_sub_sub_cancel_right]
    have hc := F.trail_cone hx hd s hp le_rfl h₀ (ht (t*u))
    have hf := (Input.fine_range hd).1
    have hh := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hc)
      (by positivity : 0 < 0.15+2*x.q*x.fine)
    exact hc.trans (mul_le_of_le_one_left hh (by linarith [hx.fine hd (show x.q ≤ x.q+1 by omega)]))
  simp only [one_mul]; exact F.aligned hx hd s hp hD hb (ht u) hu (hv.dir u)

end Family
end Baker

#print axioms Baker.Family.corridor_path
