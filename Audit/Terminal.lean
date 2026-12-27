module

public import Audit.Flight

/-! Proposition 2, case III. Neither a return path nor a placement is a
premise: the proof constructs both using the model phase and V₀. -/

@[expose] public section

open Set Real
open scoped unitInterval

namespace Baker

variable {C : Trial} {x : Input} {N : ℕ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)
  (hs : x.Scale (log C.R)) (he : x.E ≤ 1.22) (hq : x.q = 0)

include h hd hx hs he hq in
theorem Trial.terminal_return (ho : C.Output x) (hX : C.X = C.V₀ x)
    (hm : x.model C.t x.k = C.h * exp (x.u x.k - log C.R))
    {g : ℂ → ℂ} {b : ℂ} (hp : C.Perturb x g b) : C.Works x g b := by
  have hu := hx.u_bounds hd x.k
  have hb := hs.last he hq
  have hr := h.r_large hd
  have hl : -0.225 * log C.R ≤ x.u x.k - log C.R := by linarith [hu.1]
  have hh : x.u x.k ≤ 0.96 * log C.R := by linarith [hu.2]
  have hit {z : ℂ} (hz : C.flat z) : ‖g z / C.X - 1‖ ≤ narrow := by
    rw [hX]; exact hp.flatten h hd hx ho hz
  apply hp.works h hd hx hs ho
  · intro z hz
    rw [Input.n, hq, Nat.add_zero] at hz
    exact hit (h.in_flat hd hl (by linarith) hm hz)
  intro H hH hD
  let s := 0.96 * log C.R - x.u x.k
  let V := fun t : I => (((t:ℝ)*s:ℝ):ℂ)
  have hv0 : V 0 = 0 := by simp [V]
  have hν : x.ν = 0.96 := ite_eq_left ⟨he, hq⟩
  refine ⟨V, by unfold V; fun_prop, by rw [hv0, norm_zero]; exact div_nonneg (exp_pos _).le (by norm_num),
    ?_, fun t => ?_⟩
  · simp [V, hν, s]
  have hs0 : 0 ≤ s := sub_nonneg.mpr hh
  have ht := mul_nonneg t.property.1 hs0
  have ht' := mul_le_of_le_one_left hs0 t.property.2
  have ht'' : (t:ℝ)*s ≤ 0.96 * log C.R - x.u x.k := ht'
  refine ⟨?_, ?_, ?_, ?_⟩
  · let z := x.model C.t x.k * Complex.exp (V t)
    have hn := mul_ne_zero (Input.model_ne hx C.t x.k) (Complex.exp_ne_zero (V t))
    have hz : z = C.h * exp (x.u x.k - log C.R + t*s) := by
      unfold z V
      rw [hm, ← Complex.ofReal_exp, mul_assoc, ← Complex.ofReal_mul, exp_add]
    have hz' := h.in_flat hd (s := x.u x.k - log C.R + t*s) (by linarith) (by linarith) hz
      (z := z) (by rw [div_self hn, sub_self, norm_zero]; exact (exp_pos _).le)
    exact hH (hH (hD.disk (hp.trap h hd hx ho (hit hz'))))
  · rw [show V t = _ from rfl, Complex.ofReal_re]; linarith [hx.u_ge x.k, hx.L_pos]
  · simp [V]
  · simp [V]; linarith

include hd hx he hq in
theorem terminal : ∃ C : Trial, C.Placed x ∧ C.Output x ∧
    ∀ g b, C.Perturb x g b → C.Works x g b := by
  obtain ⟨r, hr⟩ := hx.choose_scale hd
  have hβ : |(0:ℝ)| ≤ 0.3/x.d := by rw [abs_zero]; positivity
  let A := x.trial r 1 0 ((exp r)^70)
  have hA : A.Placed x := (Input.place hx hr hd norm_one hβ
    (X := ((exp r:ℂ)^70)) (by rw [norm_pow, Complex.norm_real, norm_of_nonneg (exp_pos _).le])).1
  have har : log A.R = r := by unfold A; rw [x.trial_norm norm_one, log_exp]
  have hl := (hA.V₀_size hd hx).1
  have hh := (hA.V₀_size hd hx).2
  rw [har] at hl hh
  have hp := (exp_pos _).trans_le (hr.lower hx hd)
  have h1 := mul_le_mul_of_nonneg_right hd.big hp.le
  have hX : (exp r)^70 ≤ ‖A.V₀ x‖ := by
    rw [← log_le_log_iff (by positivity) (norm_pos_iff.mpr (hA.V₀_ne hd hx)), log_pow, log_exp]
    push_cast; linarith
  let C := x.trial r 1 0 (A.V₀ x)
  obtain ⟨hc, hs⟩ := Input.place hx hr hd norm_one hβ hX
  change C.Placed x at hc
  have hR : log C.R = r := by unfold C; rw [x.trial_norm norm_one, log_exp]
  have ho := hc.output hd hx (by rw [hR]; change log ‖A.V₀ x‖ ≤ _; linarith)
  refine ⟨C, hc, ho, fun g b hg => Trial.terminal_return hc hd hx hs he hq ho rfl ?_ hg⟩
  rw [hR]
  change x.model (x.turn 1 (x.ψ r 0)) x.k = -(1 * exp r) * cis 0 * _
  rw [Input.phase_k hx norm_one, show x.ψ r 0 = 0 by simp [Input.ψ, not_lt.mpr he, hq],
    show x.angle (x.turn 1 0) 0 x.q = 0 by simp [Input.angle, hq, Input.S], cis_zero,
    mul_one, mul_one, neg_mul, mul_assoc, ← Complex.ofReal_mul, ← exp_add, add_sub_cancel]

end Baker

#print axioms Baker.terminal
