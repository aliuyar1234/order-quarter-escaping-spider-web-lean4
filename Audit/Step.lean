module

public import Audit.Stages
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The finite assertion `OneStep`, proved in `Routes`. It quantifies over one input
polynomial, a center, a time and a target. The new polynomial must work for
all later perturbations. No infinite sequence or limiting function is supplied.
-/

@[expose] public section

open Set Real Metric

namespace Baker

structure Input where
  d : ℕ
  a : ℂ
  roots : Fin (d - 1) → ℂ
  y : ℂ
  s : ℕ
  q : ℕ
  E : ℝ

namespace Input

noncomputable def P' (x : Input) (z : ℂ) := (x.d : ℂ) * x.a * ∏ j, (z - x.roots j)
noncomputable def T (x : Input) := target x.d x.q x.E
noncomputable def B (x : Input) := ‖x.y‖ ^ exp (2 * (x.d : ℝ) ^ (1/4 : ℝ))
noncomputable def σ (x : Input) := exp (-((x.d : ℝ) ^ (0.88 : ℝ)))
noncomputable def δ (x : Input) := exp (-((x.d : ℝ) ^ 4))

structure Legal (N : ℕ) (x : Input) : Prop where
  threshold : N ≤ x.d
  big : 100 < x.d
  even : Even x.d
  nz : x.a ≠ 0
  lower : (x.d : ℝ) ≤ log ‖x.y‖
  upper : log ‖x.y‖ ≤ (x.d : ℝ) ^ 2
  lead : |log ‖x.a‖| ≤ log ‖x.y‖
  old : ∀ j, ‖x.roots j‖ ≤ exp (log ‖x.y‖ / 10)
  time : (x.s : ℝ) ≤ (x.d : ℝ) ^ (0.1 : ℝ)
  target_lo : 1 < x.T
  target_hi : x.T ≤ exp ((x.d : ℝ) ^ (1/4 : ℝ))
  mantissa : 1/100 < x.E ∧ x.E ≤ (x.d : ℝ) / 100

/-- The entire perturbations suffice for the limiting product. -/
structure Fits (x : Input) (f : ℂ → ℂ) (b : ℂ) : Prop where
  entire : Differentiable ℂ f
  zero : f 0 = 0
  unit : ‖b‖ = 1
  rot : ‖b - 1‖ ≤ x.σ
  err : ∃ e : ℂ → ℂ, Differentiable ℂ e ∧ (∀ z, ‖z‖ ≤ x.B → ‖e z‖ ≤ x.δ) ∧
    ∀ z, deriv f z = b * x.P' z * (1 + e z)

end Input

structure Factor where
  point : ℂ
  mult : ℕ

noncomputable def Factor.val (h : Factor) (z : ℂ) := (1 - z / h.point) ^ h.mult

def Factor.size (h : Factor) (s : ℕ) : Prop :=
  (2 : ℝ)^s ≤ ‖h.point‖ ∧ (h.mult : ℝ) ≤ ‖h.point‖ ^ (1/4 : ℝ)

structure Transfer (x y : Input) (f : ℂ → ℂ) (c c' : ℂ) : Prop where
  enter : MapsTo (f^[y.s - x.s]) (disk c x.d) (disk c' y.d)
  far : ∀ k < y.s - x.s, ∀ z ∈ disk c x.d, ‖x.y‖ / 2 ≤ ‖f^[k] z‖
  pull : ∀ H, f ⁻¹' H ⊆ H → disk c' y.d ⊆ H →
    ((1.22 < x.E ∨ 0 < x.q) → request c' y.d y.q y.E H) → request c x.d x.q x.E H

/-- Consequences of the choices in Proposition 2. The two quarter-budget
inequalities and their halving rules suffice for all future errors. -/
structure Extension (x y : Input) where
  h : Factor
  X : Factor
  rot : ℂ
  step : x.s < y.s
  grow : x.B ≤ y.B
  unit : ‖rot‖ = 1
  hsize : h.size x.s
  Xsize : X.size x.s
  spike : ‖h.point‖ ^ (1/4 : ℝ) ≤ 2 * (h.mult : ℝ)
  derivative : ∀ z, y.P' z = rot * x.P' z * (h.val z * X.val z)
  smallRot : ‖rot - 1‖ ≤ x.σ / 4
  smallPair : ∀ z, ‖z‖ ≤ x.B → ‖h.val z * X.val z - 1‖ ≤ x.δ / 4
  nextRot : y.σ ≤ x.σ / 2
  nextPair : y.δ ≤ x.δ / 2
  shrink : 1.22 < x.E → y.q = x.q ∧ y.E = 0.88 * x.E
  drop : x.E ≤ 1.22 → 0 < x.q → y.q + 1 = x.q ∧ y.E = 0.001 * y.d
  restart : x.E ≤ 1.22 → x.q = 0 → y.T = (((2 * y.d) ^ (y.s + 2) : ℕ) : ℝ)
  transfer : ∀ f b, y.Fits f b → Transfer x y f (b * rot * x.y) (b * y.y)

/-- The same degree threshold works for the input and the output. -/
def OneStep : Prop := ∃ N, ∀ x : Input, x.Legal N → ∃ y : Input, y.Legal N ∧ Nonempty (Extension x y)

namespace Input

theorem start (N : ℕ) : ∃ x : Input, x.Legal N ∧ x.s = 0 ∧
    ∀ z, x.P' z = (x.d : ℂ) * z ^ (x.d - 1) := by
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound (by norm_num : (0:ℝ) < 1/3))
  obtain ⟨n, hn⟩ := exists_nat_gt L
  let d := 2 * (n + N + 400)
  have hdn : 400 ≤ d := by unfold d; omega
  have hd : 400 ≤ (d : ℝ) := by exact_mod_cast hdn
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  have ht : (d : ℝ)^2 * 4 ≤ exp ((d : ℝ) ^ (1/4 : ℝ)) := by
    have h := hL d (hn.le.trans (Nat.cast_le.mpr (by unfold d; omega)))
    simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hd1), abs_of_nonneg (by positivity :
      0 ≤ (d : ℝ) ^ (1/4 : ℝ))] at h
    refine (mul_le_mul_of_nonneg_left (by linarith : 4 ≤ (d : ℝ)) (sq_nonneg _)).trans ?_
    rw [← pow_succ, ← log_le_iff_le_exp (by positivity), log_pow]
    push_cast
    linarith
  let x : Input := ⟨d, 1, fun _ => 0, (exp d : ℝ), 0, 2, 4⟩
  have hy : log ‖x.y‖ = d := by
    change log ‖(↑(exp d) : ℂ)‖ = d
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), log_exp]
  refine ⟨x, ?_, rfl, fun z => by simp [x, P']⟩
  refine ⟨by change N ≤ d; unfold d; omega, by change 100 < d; omega, even_two_mul _,
    one_ne_zero, hy.ge, ?_, ?_, ?_, ?_, ?_, ht, ?_⟩
  · rw [hy]; exact le_self_pow₀ hd1 (by norm_num : (2:ℕ) ≠ 0)
  · rw [hy]; simp [x]
  · intro j; exact (norm_zero.trans_le (exp_pos _).le)
  · simp only [x, Nat.cast_zero]; positivity
  · change (1:ℝ) < (d : ℝ)^2 * 4; linarith only [one_le_pow₀ hd1 (n := 2)]
  · change (1:ℝ)/100 < 4 ∧ 4 ≤ (d : ℝ)/100; constructor <;> linarith

namespace Legal

variable {N : ℕ} {x : Input} (h : x.Legal N)

include h

theorem degree : 100 < (x.d : ℝ) := by exact_mod_cast h.big

theorem scale : 4 * (x.d : ℝ) ≤ ‖x.y‖ := by
  have hy : 0 < ‖x.y‖ := by
    by_contra! hz
    have := h.lower
    rw [le_antisymm hz (norm_nonneg _), log_zero] at this
    linarith [h.degree]
  have he : exp ((x.d : ℝ) / 2) ^ 2 ≤ ‖x.y‖ := by
    rw [sq, ← exp_add, add_halves, ← le_log_iff_exp_le hy]
    exact h.lower
  have hm := pow_le_pow_left₀ (by positivity) (add_one_le_exp ((x.d : ℝ) / 2)) 2
  nlinarith [h.degree, hm.trans he]

theorem large : (x.s : ℝ) + 1 < ‖x.y‖ / 2 := by
  have hs : (x.s : ℝ) ≤ x.d := h.time.trans
    (rpow_le_self_of_one_le (by linarith [h.degree]) (by norm_num))
  linarith [h.scale, h.degree]

theorem outer : ‖x.y‖ ^ x.T ≤ x.B := by
  apply rpow_le_rpow_of_exponent_le (by linarith [h.degree, h.scale])
  exact h.target_hi.trans (exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) one_le_two))

theorem base : ‖x.y‖ ≤ x.B :=
  (Real.self_le_rpow_of_one_le (by linarith [h.scale, h.degree]) h.target_lo.le).trans h.outer

theorem error : x.δ ≤ 1 / 2 := by
  have hp : (1:ℝ) ≤ (x.d : ℝ)^4 := one_le_pow₀ (by linarith [h.degree])
  rw [δ, exp_neg, one_div]
  exact inv_anti₀ two_pos (by linarith [add_one_le_exp ((x.d : ℝ)^4)])

private theorem modelBound {r : ℝ} (hr : ‖x.y‖ ≤ r) (z : ℂ) (hz : ‖z‖ ≤ r) :
    2 * ‖x.P' z‖ * r ≤ r ^ (2 * x.d) := by
  have hr2 : 2 ≤ r := by linarith [h.degree, h.scale]
  have hr0 : 0 < r := by linarith
  have hy : 0 < ‖x.y‖ := by linarith [h.degree, h.scale]
  have ha : ‖x.a‖ ≤ r :=
    ((log_le_log_iff (norm_pos_iff.mpr h.nz) hy).mp (le_trans (le_abs_self _) h.lead)).trans hr
  have hrts (j) : ‖z - x.roots j‖ ≤ 2*r := by
    have hl : exp (log ‖x.y‖ / 10) ≤ ‖x.y‖ := by
      rw [← le_log_iff_exp_le hy]; linarith [h.lower, h.degree]
    linarith [norm_sub_le z (x.roots j), (h.old j).trans hl]
  have hp : ‖∏ j, (z - x.roots j)‖ ≤ (2*r) ^ (x.d - 1) := by
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (z - x.roots j))
      (fun j _ => hrts j)
  have hdeg : x.d = (x.d - 2) + 2 := by have := h.big; omega
  have he : 2 * x.d = 2 * (x.d - 2) + 4 := by omega
  rw [P', norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ 2 * (r/4 * r * (2*r)^(x.d - 1)) * r := by
      gcongr
      linarith [h.scale]
    _ = (2*r)^(x.d - 2) * r^4 := by
      rw [show x.d - 1 = x.d - 2 + 1 by omega, pow_succ]; ring
    _ ≤ r ^ (2 * x.d) := by
      rw [he, pow_add, pow_mul]
      gcongr
      nlinarith

theorem bound {f : ℂ → ℂ} {b : ℂ} (hf : x.Fits f b) {r : ℝ} (hr : ‖x.y‖ ≤ r)
    (hr' : r ≤ ‖x.y‖ ^ x.T) (z : ℂ) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ r ^ (2 * x.d) := by
  have hr0 : 0 < r := by linarith [h.degree, h.scale]
  obtain ⟨e, _, he, heq⟩ := hf.err
  have hu (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) : ‖deriv f w‖ ≤ r^(2*x.d) / r := by
    rw [mem_closedBall, dist_zero_right] at hw
    have hsmall := he w (hw.trans (hr'.trans h.outer))
    have he' : ‖1 + e w‖ ≤ 2 := by
      have := norm_add_le (1:ℂ) (e w)
      rw [norm_one] at this
      linarith [h.error]
    rw [heq, norm_mul, norm_mul, hf.unit, one_mul, mul_comm, le_div_iff₀ hr0]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
      hr0.le).trans (h.modelBound hr w hw)
  have H := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => hf.entire w) hu (mem_closedBall_self hr0.le) (show z ∈ closedBall (0:ℂ) r by
      simpa [mem_closedBall] using hz)
  rw [hf.zero, sub_zero, sub_zero] at H
  exact H.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (div_mul_cancel₀ _ hr0.ne'))

end Legal
end Input
end Baker
