module

public import Audit.Targets
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
The two new factors and the polynomial they determine. The degree, root
list, coefficient, primitive vanishing at zero and new center are computed
from the old input and three parameters h, X, t. No output input is assumed.
-/

@[expose] public noncomputable section

open Real Set

namespace Baker

def evenFloor (r : ℝ) := 2 * ⌊r / 2⌋₊

theorem evenFloor_bounds {r : ℝ} (hr : 0 ≤ r) :
    r - 2 < (evenFloor r : ℝ) ∧ (evenFloor r : ℝ) ≤ r := by
  unfold evenFloor; push_cast
  constructor <;> linarith [Nat.lt_floor_add_one (r/2), Nat.floor_le (by positivity : 0 ≤ r/2)]

structure Trial where
  h : ℂ
  X : ℂ
  t : ℝ

namespace Trial

variable (C : Trial) (x : Input)

def R := ‖C.h‖
def p := evenFloor (C.R ^ (1/4 : ℝ))
def m := evenFloor ((C.p : ℝ) / 1000000)
def D := x.d - 1 + C.p + C.m + 1
def rot := Complex.exp (C.t * Complex.I)
def left : Factor := ⟨C.h, C.p⟩
def right : Factor := ⟨C.X, C.m⟩
def Q' (z : ℂ) := C.rot * x.P' z * (C.left.val z * C.right.val z)

theorem primitive : ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ Q 0 = 0 ∧ deriv Q = C.Q' x := by
  have hh : Differentiable ℂ (C.Q' x) := by
    unfold Q' Input.P' Factor.val; fun_prop
  obtain ⟨f, h0, hf⟩ := hh.isExactOn_univ.with_val_at 0 0
  exact ⟨f, fun z => (hf z (mem_univ _)).differentiableAt, h0,
    funext fun z => (hf z (mem_univ _)).deriv⟩

def Q := (C.primitive x).choose
def Y := C.Q x C.X

theorem polynomial : Differentiable ℂ (C.Q x) ∧ C.Q x 0 = 0 ∧ deriv (C.Q x) = C.Q' x :=
  (C.primitive x).choose_spec

def lead := C.rot * (x.d : ℂ) * x.a * ((-1/C.h)^C.p * (-1/C.X)^C.m) / (C.D x : ℂ)

def roots : Fin (C.D x - 1) → ℂ :=
  Fin.append (Fin.append x.roots (fun _ : Fin C.p => C.h)) (fun _ : Fin C.m => C.X)

def out (q : ℕ) (E : ℝ) : Input :=
  ⟨C.D x, C.lead x, C.roots x, C.Y x, x.time, q, E⟩

/-- Only the lower reserve on log R is needed from the asymptotic in (2.5). -/
structure Placed : Prop where
  scale : exp (0.99 * (x.d : ℝ) ^ (0.90 : ℝ)) ≤ log C.R
  remote : C.R ^ 70 ≤ ‖C.X‖
  turn : |C.t| ≤ 5 / (x.d : ℝ) ^ x.k

structure Output : Prop where
  lower : (C.D x : ℝ) ≤ log ‖C.Y x‖
  upper : log ‖C.Y x‖ ≤ (C.D x : ℝ) ^ 2
  lead : |log ‖C.lead x‖| ≤ log ‖C.Y x‖
  outer : ‖C.X‖ ≤ exp (log ‖C.Y x‖ / 10)

theorem unit : ‖C.rot‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem p_bounds : C.R ^ (1/4 : ℝ) - 2 < (C.p : ℝ) ∧ (C.p : ℝ) ≤ C.R ^ (1/4 : ℝ) :=
  evenFloor_bounds (rpow_nonneg (norm_nonneg _) _)

theorem m_bounds : (C.p : ℝ) / 1000000 - 2 < (C.m : ℝ) ∧ (C.m : ℝ) ≤ (C.p : ℝ) / 1000000 :=
  evenFloor_bounds (by positivity)

theorem degree (hd : 0 < x.d) : C.D x = x.d + C.p + C.m := by unfold D; omega

theorem increases : x.d ≤ C.D x := by unfold D; omega

theorem all_roots {b : ℝ} (ho : ∀ i, ‖x.roots i‖ ≤ b) (hh : C.R ≤ b) (hX : ‖C.X‖ ≤ b) :
    ∀ j, ‖C.roots x j‖ ≤ b := by
  unfold roots
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simpa only [Fin.append_left] using ho l
    · rw [Fin.append_right]; exact hh
  · rw [Fin.append_right]; exact hX

theorem prod_roots (z : ℂ) :
    ∏ j, (z - C.roots x j) = (∏ j, (z - x.roots j)) * (z - C.h)^C.p * (z - C.X)^C.m := by
  change ∏ j, (z - Fin.append (Fin.append x.roots (fun _ : Fin C.p => C.h))
    (fun _ : Fin C.m => C.X) j) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_const]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_const]

theorem pair_bound (z : ℂ) : ‖C.left.val z * C.right.val z - 1‖ ≤
    exp (C.p * (‖z‖ / C.R) + C.m * (‖z‖ / ‖C.X‖)) - 1 := by
  have h := Finset.univ.norm_prod_one_add_sub_one_le (Fin.append
    (fun _ : Fin C.p => -(z/C.h)) (fun _ : Fin C.m => -(z/C.X)))
  rw [Fin.prod_univ_add, Fin.sum_univ_add] at h
  simpa only [Fin.append_left, Fin.append_right, Fin.prod_const, Fin.sum_const,
    nsmul_eq_mul, norm_neg, norm_div, sub_eq_add_neg, left, right, Factor.val, R] using h

namespace Placed

variable {C : Trial} {x : Input} (h : C.Placed x)

include h

theorem one : 1 < C.R := (log_pos_iff (norm_nonneg _)).mp ((exp_pos _).trans_le h.scale)

theorem distant : C.R ≤ ‖C.X‖ := (le_self_pow₀ h.one.le (by norm_num : (70:ℕ) ≠ 0)).trans h.remote

theorem nz : C.h ≠ 0 ∧ C.X ≠ 0 :=
  ⟨norm_pos_iff.mp (zero_lt_one.trans h.one), norm_pos_iff.mp ((zero_lt_one.trans h.one).trans_le h.distant)⟩

theorem lead_ne {N : ℕ} (hx : x.Legal N) : C.lead x ≠ 0 := by
  have hd : 0 < x.d := by have := hx.big; omega
  have hD := hd.trans_le (C.increases x)
  have hr : C.rot ≠ 0 := norm_pos_iff.mp (by rw [C.unit]; norm_num)
  unfold lead
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr (by positivity)) hx.nz)
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) h.nz.1))
      (pow_ne_zero _ (div_ne_zero (by norm_num) h.nz.2)))) (by positivity)

theorem derivative (q : ℕ) (E : ℝ) (z : ℂ) : (C.out x q E).P' z = C.Q' x z := by
  have hD : (C.D x : ℂ) ≠ 0 := by unfold D; positivity
  have factor (a : ℂ) (ha : a ≠ 0) : 1 - z/a = (-1/a)*(z-a) := by field_simp; ring
  change (C.D x : ℂ) * C.lead x * (∏ i, (z - C.roots x i)) = _
  rw [lead, mul_div_cancel₀ _ hD, C.prod_roots]
  unfold Q' Input.P' Factor.val left right
  simp only [factor _ h.nz.1, factor _ h.nz.2, mul_pow]
  ring

theorem fits (q : ℕ) (E : ℝ) : (C.out x q E).Fits (C.Q x) 1 := by
  refine ⟨(C.polynomial x).1, (C.polynomial x).2.1, norm_one, ?_, fun _ => 0,
    differentiable_const _, fun z _ => by rw [norm_zero]; exact (exp_pos _).le, ?_⟩
  · rw [sub_self, norm_zero]; exact (exp_pos _).le
  intro z
  rw [h.derivative, (C.polynomial x).2.2]; simp

end Placed
end Trial
end Baker

#print axioms Baker.Trial.Placed.derivative
