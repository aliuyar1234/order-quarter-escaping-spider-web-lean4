module

public import Audit.Compare

/-! The angular loss of the first regular step can be paid once. All
steps after it, going forward from a crossing, use the fine estimate. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker.Trial

variable {C : Trial} {x : Input} {N j : ℕ} {Z U v u b : ℂ} {g : ℂ → ℂ} (h : C.Placed x)
  (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)
  (hc : C.Corridor x (C.roof x))

include h hd hx hp hc

theorem compare_step {W V : ℂ} {a c : ℝ} {S : Set ℂ}
    (hz : C.Rung x g Z W) (hu : C.Rung x (C.Q x) U V)
    (hS : Expands (C.regular x (C.Q x)) S (x.d/2)) (hZ : Z ∈ S) (hU : U ∈ S)
    (hs : ∀ z ∈ S, |(deriv (C.regular x (C.Q x)) z).im| ≤ c*(deriv (C.regular x (C.Q x)) z).re)
    (hl : 0 ≤ c) (hr : c ≤ 0.05) (ha : 0 ≤ a) (ha' : a ≤ 0.5)
    (hv : Slope a (1000*eta (C.D x)) (W-V)) : Slope (a+2*c) (1000*eta (C.D x)) (Z-U) := by
  have he : ‖C.regular x (C.Q x) Z-C.regular x (C.Q x) U - (W-V)‖ ≤ 200*eta (C.D x) := by
    rw [show W-V = C.regular x g Z-C.regular x (C.Q x) U by rw [hz.2, hu.2, add_sub_add_left_eq_sub],
      sub_sub_sub_cancel_right, norm_sub_rev]
    exact (hc.info h hd hx hp hz.1).error.trans (mul_le_mul_of_nonneg_left (sigma_eta hd) (by norm_num))
  have ht : 0 < eta (C.D x) := exp_pos _
  exact (hS.pull (by linarith [hd.big]) hl hr hs hU hZ ha ha' (by positivity)
    (hv.move ha (by linarith) he)).1.weaken le_rfl (by linarith)

include ho

theorem compare_high (hj : j ≤ x.q) (hz : C.Trail x g v j Z) (hu : C.Trail x (C.Q x) u j U)
    (hl : log ‖C.X‖ ≤ Z.re) (hr : log ‖C.X‖ ≤ U.re)
    (hv : Directed (C.D x) v) (hi : (Complex.log u).im = 0) :
    Slope (0.2+2*j*x.fine) (1000*eta (C.D x)) (Z-U) := by
  induction j generalizing Z U with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact compare_top h hd hx ho hp hz hu hl hr hv hi
  | succ j ih =>
    have hQ : C.Perturb x (C.Q x) 1 := h.fits 0 0
    obtain ⟨W, hz, hw⟩ := hz
    obtain ⟨V, hu, hV⟩ := hu
    have h₀ : 10 ≤ log ‖C.X‖ := by linarith [h.logX, h.r_large hd]
    have hh := ih (by omega) hw hV (hz.up h hd hx ho hp hc (h₀.trans hl))
      (hu.up h hd hx ho hQ hc (h₀.trans hr))
    let S := C.strip x ∩ {z : ℂ | log ‖C.X‖ ≤ z.re}
    have he := hc.expands h hd hx hQ
    have hS := he.sub (show Convex ℝ S from he.cv.inter (convex_halfSpace_re_ge _)) inter_subset_left
    have hf := Input.fine_range hd
    rw [Nat.cast_add, Nat.cast_one, show (0.2:ℝ)+2*(j+1)*x.fine = 0.2+2*j*x.fine+2*x.fine by ring]
    exact compare_step h hd hx hp hc hz hu hS ⟨hz.1,hl⟩ ⟨hu.1,hr⟩
      (fun _ hZ => hc.fine h hd hx hQ hZ.1 (.inr hZ.2)) hf.1 hf.2 (by have := hf.1; positivity)
      (by linarith [hx.fine hd (show j ≤ x.q+1 by omega)]) hh

theorem compare_low (hj : j+1 ≤ x.q) (hz : C.Trail x g v (j+1) Z) (hu : C.Trail x (C.Q x) u (j+1) U)
    (hl : 10 ≤ Z.re) (hr : 10 ≤ U.re) (hv : Directed (C.D x) v) (hi : (Complex.log u).im = 0) :
    Slope 0.5 (1000*eta (C.D x)) (Z-U) := by
  have hQ : C.Perturb x (C.Q x) 1 := h.fits 0 0
  obtain ⟨W, hz, hw⟩ := hz
  obtain ⟨V, hu, hV⟩ := hu
  have hh := compare_high h hd hx ho hp hc (by omega) hw hV (hz.up h hd hx ho hp hc hl)
    (hu.up h hd hx ho hQ hc hr) hv hi
  have hf := hx.fine hd (show j ≤ x.q+1 by omega)
  exact (compare_step h hd hx hp hc hz hu (hc.expands h hd hx hQ) hz.1 hu.1
    (fun _ hZ => (hc.info h hd hx hQ hZ).angle) (by norm_num) le_rfl
    (by have := (Input.fine_range hd).1; positivity) (by linarith) hh).weaken (by linarith) le_rfl

end Baker.Trial

namespace Baker.Family

variable {x : Input} {N : ℕ} {Z U v u b : ℂ} {g : ℂ → ℂ}
  (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I) (hp : (F.trial s).Perturb x g b)

include hx hd hp

theorem high_cross (hz : (Z-(F.trial s).rise x g).re = 0) : 10 ≤ Z.re ∧
    (x.q = 0 → log ‖(F.trial s).X‖ ≤ Z.re) := by
  have h := F.placed hx hd s
  have hh := (hp.critical_log h hd hx (F.output hx hd s)).2.1
  have he := (F.bottom_rise hx hd s hp).1
  have hr := h.r_large hd
  rw [Trial.alt] at he; rw [Complex.sub_re] at hz
  rw [F.logR] at hr he hh
  have ht := mul_le_mul_of_nonneg_right hd.big (by linarith : 0 ≤ F.r)
  exact ⟨by linarith, fun hq => by linarith [F.X_high hx hd s (F.active.resolve_right (by omega))]⟩

theorem compare (hz : (F.trial s).Trail x g v x.q Z)
    (hu : (F.trial s).Trail x ((F.trial s).Q x) u x.q U)
    (hl : (Z-(F.trial s).rise x g).re = 0) (hr : (U-(F.trial s).rise x ((F.trial s).Q x)).re = 0)
    (hv : Directed ((F.trial s).D x) v) (hi : (Complex.log u).im = 0) :
    Slope 0.5 (1000*eta ((F.trial s).D x)) (Z-U) := by
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  have h₁ := F.high_cross hx hd s hp hl
  have h₂ := F.high_cross hx hd s (h.fits 0 0) hr
  by_cases hq : x.q = 0
  · rw [hq] at hz hu
    exact (Trial.compare_top h hd hx ho hp hz hu (h₁.2 hq) (h₂.2 hq) hv hi).weaken (by norm_num) le_rfl
  rw [show x.q = x.q-1+1 by omega] at hz hu
  exact Trial.compare_low h hd hx ho hp (F.long hx hd s (by omega)) (by omega) hz hu h₁.1 h₂.1 hv hi

end Baker.Family
