module

public import Audit.Selection

/-! Continuous exact choice of X in both nonterminal rows. The parameter
in I = [0,1] indexes the angle of h. All this precedes g, b, H and the
incoming path. -/

@[expose] public noncomputable section

open Real Metric Set
open scoped unitInterval

namespace Baker

def Input.β (x : Input) (s : I) := (0.6*(s:ℝ) - 0.3)/x.d

theorem Input.β_bound (x : Input) (s : I) : |x.β s| ≤ 0.3 / x.d := by
  rw [β, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x.d)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [s.property.1],
    by linarith [s.property.2]⟩) (by positivity)

theorem Input.β_cont (x : Input) : Continuous x.β := by unfold β; fun_prop

def Trial.start (C : Trial) (x : Input) (i : ℕ) := (C.Q x)^[i] (C.entrance x 1)

structure Family (x : Input) where
  r : ℝ
  v : ℂ
  X : I → ℂ
  active : x.active
  scale : x.Scale r
  unit : ‖v‖ = 1
  axis : x.a * v ^ x.d = v * ‖x.a‖
  continuous : Continuous X
  close : ∀ s, ‖X s / x.aim r v (x.β s) - 1‖ ≤ narrow/3
  hit : ∀ s, (x.trial r v (x.β s) (X s)).start x (x.n+1) = X s

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)

include hx hd in
theorem Trial.start_tube {C : Trial} (hc : C.Placed x) (hs : x.Scale (log C.R))
    {i : ℕ} (hi : i ≤ x.n) : ‖C.start x i / x.model C.t i - 1‖ ≤ tube x.d := by
  have hg := C.innerQ x
  have hm : C.entrance x 1 ∈ disk (C.entrance x 1) x.d :=
    mem_ball_self (mul_pos (norm_pos_iff.mpr (hg.entrance_ne hx hd)) (exp_pos _))
  exact (hg.orbit hc hx hd hs hi hm).1

include hx hd in
theorem placement (hk : x.active) : Nonempty (Family x) := by
  obtain ⟨r, hs⟩ := hx.choose_scale hd
  obtain ⟨v, hv, ha⟩ := Input.direction hx
  let A := fun s => x.aim r v (x.β s)
  let X := fun s (w : ℂ) => A s * (1 + w/10)
  let C := fun s w => x.trial r v (x.β s) (X s w)
  let F := fun s w => 10 * ((C s w).start x (x.n+1) / A s - 1)
  have hn (s) : A s ≠ 0 := hs.aim_ne hx hd hk _ _
  have hX (s w) (hw : ‖w‖ ≤ 1) : ‖X s w / A s - 1‖ ≤ 1/10 := by
    unfold X
    rw [mul_div_cancel_left₀ _ (hn s), add_sub_cancel_left, norm_div, Complex.norm_ofNat]
    linarith
  have hc (s w) (hw : ‖w‖ ≤ 1) : (C s w).Placed x :=
    (hs.offer hx hd hk hv (x.β_bound s) (hX s w hw)).1
  have hA : Continuous A := (x.continuous_aim r v).comp x.β_cont
  have cf (w : ℂ) (hw : ‖w‖ ≤ 1) : Continuous (fun s => F s w) := by
    have hi := Trial.continuous_iter x (fun s => C s w) (fun s => x.trial_norm hv r (x.β s) (X s w))
      (by simp only [C, Input.trial, cis]; have := x.β_cont; fun_prop)
      ((x.continuous_turn r v).comp x.β_cont) (hA.mul_const _)
      (fun s => (hc s w hw).nz.1) (fun s => (hc s w hw).nz.2) (x.n+1)
    exact continuous_const.mul ((hi.div hA hn).sub continuous_const)
  have df (s w) (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ (F s) w := by
    have hi := Trial.analytic_iter x (C s w).h (C s w).t (X := X s)
      (by unfold X; fun_prop) (show X s w ≠ 0 from (hc s w hw).nz.2) (x.n+1)
    exact ((hi.div_const (A s)).sub_const 1).const_mul 10
  have bf (s w) (hw : ‖w‖ ≤ 1) : ‖F s w‖ ≤ 10*(narrow/3) := by
    have h := hc s w hw
    have hr : log (C s w).R = r := by unfold C; rw [x.trial_norm hv, log_exp]
    have ht := Trial.start_tube hx hd h (hr.symm ▸ hs) (le_refl x.n)
    have hi := Input.impact hx hd hs hk hv ha (x.β_bound s) (hX s w hw) (h.fits 0 0) ht
    unfold F
    rw [norm_mul, Trial.start, Function.iterate_succ_apply', Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  obtain ⟨w, hw, hf⟩ := small_fixed (by linarith [narrow_small] : 10*(narrow/3) ≤ 1/10) cf df bf
  refine ⟨r, v, fun s => X s (w s), hk, hs, hv, ha, ?_, fun s => ?_, fun s => ?_⟩
  · unfold X; fun_prop
  · change ‖X s (w s) / A s - 1‖ ≤ _
    unfold X
    rw [mul_div_cancel_left₀ _ (hn s), add_sub_cancel_left, norm_div, Complex.norm_ofNat]
    linarith [(hf s).1]
  change (C s (w s)).start x (x.n+1) = X s (w s)
  have hh := (hf s).2.1
  unfold F at hh
  unfold X
  conv_rhs => rw [← hh, mul_div_cancel_left₀ _ (by norm_num : (10:ℂ) ≠ 0), add_sub_cancel,
    mul_div_cancel₀ _ (hn s)]

namespace Family

def trial (F : Family x) (s : I) := x.trial F.r F.v (x.β s) (F.X s)

variable (F : Family x) (s : I)

theorem logR : log (F.trial s).R = F.r := by unfold trial; rw [x.trial_norm F.unit, log_exp]

theorem within : ‖F.X s / x.aim F.r F.v (x.β s) - 1‖ ≤ 1/10 :=
  (F.close s).trans (by linarith [narrow_small])

include hx hd

theorem placed : (F.trial s).Placed x :=
  (F.scale.offer hx hd F.active F.unit (x.β_bound s) (F.within s)).1

theorem output : (F.trial s).Output x :=
  (F.scale.offer hx hd F.active F.unit (x.β_bound s) (F.within s)).2.2

theorem landing {g : ℂ → ℂ} {b : ℂ} (hp : (F.trial s).Perturb x g b) : (F.trial s).Landing x g := by
  intro z hz
  have h := Input.impact hx hd F.scale F.active F.unit F.axis (x.β_bound s) (F.within s) hp hz
  have ha := F.scale.aim_ne hx hd F.active F.v (x.β s)
  have hn : F.X s ≠ 0 := (F.placed hx hd s).nz.2
  let A := x.aim F.r F.v (x.β s)
  have hh := F.close s
  have hlo := norm_sub_norm_le (1:ℂ) (F.X s / A)
  rw [norm_one, norm_sub_rev] at hlo
  have h1 := norm_sub_le_norm_sub_add_norm_sub (g z / A) 1 (F.X s / A)
  rw [norm_sub_rev 1] at h1
  change ‖g z / F.X s - 1‖ ≤ _
  rw [← div_div_div_cancel_right₀ ha, div_sub_one (div_ne_zero hn ha), norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (div_ne_zero hn ha))]
  have h2 : 2/3 ≤ ‖F.X s / A‖ := by linarith [narrow_small]
  linarith [mul_le_mul_of_nonneg_left h2 narrow_pos.le]

end Family
end Baker

#print axioms Baker.placement
#print axioms Baker.Family.landing
