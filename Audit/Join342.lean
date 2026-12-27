module

public import Audit.Track342

/-! Composition and polynomial data of a complete bounded visit. -/
@[expose] public noncomputable section

open Set Real Metric

namespace Baker.Web

def duration (x : Input) (j : ℕ) := (x.k+1) + (j + (x.k+1)) + 1

namespace Ready
variable {N : ℕ} {x : Input} {C : Trial} {v u t w : ℂ} {g P : ℂ → ℂ} {j : ℕ} {b : ℂ}
    (A : Ready N x C v u t) (ht : Trip x t w j P)
include A

theorem small_rotation {g : ℂ → ℂ} (hp : C.Perturb (lifted x v u) g b) :
    ‖b-1‖ ≤ epsilon x.d := by
  apply (hp.rot.trans A.rotation).trans
  apply exp_le_exp.mpr
  linarith [A.log_cost,A.legal.L_ge,
    rpow_le_self_of_one_le A.hd.one (by norm_num : (0.95:ℝ) ≤ 1)]

theorem land {z : ℂ} (hp : C.Perturb (lifted x v u) g b)
    (hz : z ∈ disk (b*C.rot*x.y) x.d) :
    ‖z/x.y-1‖ ≤ 3 * epsilon x.d := by
  have hn : 0 < ‖x.y‖ := by linarith [A.legal.scale,A.legal.degree]
  rw [A.turn,mul_one,disk,mem_ball,dist_eq_norm,norm_mul,hp.unit,one_mul] at hz
  have hb : ‖b*x.y-x.y‖ ≤ epsilon x.d * ‖x.y‖ := by
    rw [← sub_one_mul,norm_mul]; exact mul_le_mul_of_nonneg_right (A.small_rotation hp) hn.le
  rw [div_sub_one (norm_pos_iff.mp hn),norm_div,div_le_iff₀ hn]
  linarith [norm_sub_le_norm_sub_add_norm_sub z (b*x.y) x.y,norm_nonneg (b*x.y-x.y)]

include ht in
theorem join (eq : C = craft x w) (hp : C.Perturb (lifted x v u) g b) :
    MapsTo (g^[duration x j]) (disk (b*C.rot*x.y) x.d)
      (disk (b*C.Y (lifted x v u)) (C.D (lifted x v u))) ∧
    ∃ k : ℕ, ∀ z ∈ disk (b*C.rot*x.y) x.d, ‖g^[k] z‖ ≤ 3 := by
  subst C
  have hg := A.close hp
  have hi {z : ℂ} (hz : z ∈ disk (b*(craft x w).rot*x.y) x.d) :
      ‖g^[x.k+1] z-t‖ ≤ exp (-log (craft x w).R) := by
    rw [Function.iterate_succ_apply']
    exact A.flat hp (fly A.legal A.hd ht.size hg (input_norm A.legal) (.inl ⟨rfl,rfl⟩) (A.land hp hz))
  constructor
  · intro z hz
    have hh := A.track hg ht (hi hz)
    have he := fly A.legal A.hd ht.size hg ht.size (.inr ⟨rfl,rfl⟩) hh
    have ht' := hp.wide_trap A.hc' A.hd' A.adj.wide A.ho he
    rw [duration, Function.iterate_succ_apply', Function.iterate_add_apply,
      Function.iterate_add_apply g j (x.k+1)]
    exact ht'
  refine ⟨x.k+1, fun z hz => ?_⟩
  have hl := (hi hz).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (log_pos A.hc.one).le))
  linarith [norm_sub_norm_le (g^[x.k+1] z) t, A.ht]

theorem increase : x.d ≤ C.D (lifted x v u) := by
  have h : (lifted x v u).d = x.d + 2 := degree A.legal v (-u*x.a)
  exact (by omega : x.d ≤ (lifted x v u).d).trans (C.increases _)

include ht in
theorem time : ((x.s + duration x j : ℕ) : ℝ) ≤ (C.D (lifted x v u):ℝ)^(0.1:ℝ) := by
  have hd := A.hd
  have hp := zero_lt_one.trans_le hd.one
  have hg : (x.d:ℝ)^40 ≤ (C.p:ℝ) := by
    have hh : 0 < (C.p:ℝ) := by linarith [A.hc.p_big hd]
    rw [← log_le_log_iff (by positivity) hh,log_pow]
    push_cast
    linarith [(A.hc.log_p hd).1, A.reserve10,hd.big,
      le_self_pow₀ hd.one (by norm_num : (10:ℕ) ≠ 0),log_le_sub_one_of_pos hp]
  have hb := rpow_le_rpow (by positivity) (hg.trans (A.hc'.degree_bounds A.hd').1)
    (by norm_num : (0:ℝ) ≤ 0.1)
  rw [← rpow_natCast_mul (by positivity),show ((40:ℕ):ℝ)*0.1 = ((4:ℕ):ℝ) by norm_num,rpow_natCast] at hb
  have hk := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) x.k) hd.logLo).trans
    ((Input.Legal.k_range x hd).2.trans (rpow_le_self_of_one_le hd.one (by norm_num)))
  have hs := A.legal.time.trans (rpow_le_self_of_one_le hd.one (by norm_num))
  have hj : (j:ℝ) ≤ (x.d:ℝ)^3 := by exact_mod_cast ht.limit
  unfold duration
  push_cast
  apply le_trans _ hb
  rw [pow_succ (x.d:ℝ) 3]
  linarith [mul_le_mul_of_nonneg_left hd.big (by positivity : 0 ≤ (x.d:ℝ)^3),
    le_self_pow₀ hd.one (by norm_num : (3:ℕ) ≠ 0),hd.big]

theorem sizes : (Factor.mk v 1).size x.s ∧ (Factor.mk (-v) 1).size x.s := by
  have hh : (2:ℝ)^x.s ≤ ‖v‖ := by
    rw [← log_le_log_iff (by positivity) (norm_pos_iff.mpr A.adj.nonzero),log_pow]
    have hs := A.legal.time.trans (rpow_le_self_of_one_le A.hd.one (by norm_num))
    linarith [A.adj.lower, A.hc.r_d A.hd,A.hd.big,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg (α := ℝ) x.s)]
  have he : (1:ℝ) ≤ ‖v‖ ^ (1/4:ℝ) := one_le_rpow ((one_le_pow₀ one_le_two).trans hh) (by norm_num)
  simp only [Factor.size,norm_neg,Nat.cast_one]
  exact ⟨⟨hh,he⟩,hh,he⟩

theorem small (z : ℂ) (hz : ‖z‖ ≤ x.B) : ‖pack C v z - 1‖ ≤ x.δ / 4 := by
  have hr := zero_lt_one.trans A.hc.one
  have hh : ‖z‖ ≤ exp (0.65 * log C.R) :=
    (hz.trans (A.hc.oldB A.hd A.legal)).trans (by
      rw [rpow_def_of_pos hr,exp_le_exp]; linarith [A.hc.r_large A.hd])
  apply (A.packed hh).trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  exact exp_margin (by norm_num) (by linarith [A.hc.reserve A.hd,A.hc.r_large A.hd])

end Ready
end Baker.Web
#print axioms Baker.Web.Ready.join
